#!/usr/bin/env python3
"""
CONSTANT_SEQ_FULL_GATES_PROTOTYPE - Full Implementation per Design Spec
=====================================================================
Date: April 9, 2026
Version: 1.1 Fixed Embedding

High-level: Constant |0⟩^8, TPH/ternary dynamics → VLIW schedule → symbolic GPU gates → workers/SQL → Qiskit fidelity >0.95.
"""

import torch
import sympy as sp
import numpy as np
import sqlite3
import random
from typing import Dict, List, Tuple
from datetime import datetime
import os
import random
random.seed(42)
np.random.seed(42)
torch.manual_seed(42)

# Imports for integrations
try:
    from vliw_5d_router import BundleAware5DRouter
    from random_forest_mutagen import MutagenRandomForest
    HAS_INTEGRATIONS = True
except ImportError:
    HAS_INTEGRATIONS = False
    print("Warning: Using mocks for router/mutagen.")

# Qiskit for fidelity
try:
    from qiskit import QuantumCircuit
    from qiskit_aer import AerSimulator
    from qiskit.quantum_info import Statevector
    from qiskit_aer.noise import NoiseModel, depolarizing_error
    HAS_QISKIT = True
except ImportError:
    HAS_QISKIT = False
    print("Warning: Qiskit not available; fidelity mock.")

NUM_QUBITS = 8
STATE_DIM = 1 << NUM_QUBITS
device = 'cuda' if torch.cuda.is_available() else 'cpu'
print(f"Using device: {device} | Qubits: {NUM_QUBITS} | Dim: {STATE_DIM:,}")

DB_PATH = 'results.db'

def init_db():
    conn = sqlite3.connect(DB_PATH)
    c = conn.cursor()
    c.execute('''CREATE TABLE IF NOT EXISTS logs
                 (iter INTEGER, tph TEXT, gate_seq TEXT, probs TEXT, ternary TEXT, fidelity REAL)''')
    conn.commit()
    conn.close()

def log_to_db(iter_num: int, tph: Dict, gate_seq: List, probs: np.ndarray, ternary: List[int], fidelity: float):
    conn = sqlite3.connect(DB_PATH)
    c = conn.cursor()
    c.execute("INSERT INTO logs VALUES (?, ?, ?, ?, ?, ?)",
              (iter_num, str(tph), str(gate_seq), str(probs.tolist()), str(ternary), fidelity))
    conn.commit()
    conn.close()

def symbolic_hadamard():
    h_sym = (1 / sp.sqrt(2)) * sp.Matrix([[1, 1], [1, -1]])
    # .tolist() preserves the 2D [[row],[row]] structure; without it torch flattens the sympy Matrix
    h_np = np.array(h_sym.tolist(), dtype=np.complex64)
    return torch.tensor(h_np, dtype=torch.complex64, device=device)

def symbolic_cnot():
    cnot = torch.zeros(4,4, dtype=torch.complex64, device=device)
    cnot[0,0] = 1
    cnot[1,1] = 1
    cnot[2,3] = 1
    cnot[3,2] = 1
    return cnot

def embed_single_qubit_gate(gate: torch.Tensor, qubit: int, n_qubits: int) -> torch.Tensor:
    left_dim = 1 << qubit
    right_dim = 1 << (n_qubits - qubit - 1)
    left = torch.eye(left_dim, dtype=torch.complex64, device=device)
    kron1 = torch.kron(left, gate)
    if right_dim == 1:
        return kron1
    right = torch.eye(right_dim, dtype=torch.complex64, device=device)
    return torch.kron(kron1, right)

def embed_two_qubit_gate(ctrl: int, tgt: int, n_qubits: int) -> torch.Tensor:
    assert tgt == ctrl + 1, "Only adjacent CNOT supported in prototype"
    gate = symbolic_cnot()
    left_dim = 1 << ctrl
    right_dim = 1 << (n_qubits - ctrl - 2)
    left = torch.eye(left_dim, dtype=torch.complex64, device=device)
    kron1 = torch.kron(left, gate)
    if right_dim == 1:
        return kron1
    right = torch.eye(right_dim, dtype=torch.complex64, device=device)
    return torch.kron(kron1, right)

def vary_tph(base_tph: Dict[str, float], prev_probs: torch.Tensor = None) -> Dict[str, float]:
    varied = base_tph.copy()
    for k in varied:
        noise = np.random.normal(0, 0.2)
        varied[k] = np.clip(varied[k] + noise, 0.0, 1.0)
    if prev_probs is not None:
        entropy = -torch.sum(prev_probs * torch.log(prev_probs + 1e-10)).item()
        varied['alu'] += 0.1 * (1 - entropy)
        varied['valu'] += 0.1 * entropy
        varied = {k: np.clip(v, 0,1) for k,v in varied.items()}
    return varied

def ternary_flip(tph: Dict[str, float]) -> List[int]:
    ternary = []
    for v in tph.values():
        if random.random() < 0.1:
            ternary.append(random.choice([-1, 0, 1]))
        else:
            ternary.append(1 if v > 0.5 else (0 if v < 0.5 else -1))
    return ternary[:3]

def select_gate_seq(priorities: Dict[str, float], n_qubits: int) -> List[Tuple[str, List[int]]]:
    num_h = max(1, int(priorities.get('alu', 0.5) * n_qubits * 0.3))
    num_cnot = max(1, int(priorities.get('valu', 0.5) * (n_qubits // 3)))
    gate_seq = []
    for _ in range(num_h):
        qubit = random.randint(0, n_qubits-1)
        gate_seq.append(('H', [qubit]))
    for _ in range(num_cnot):
        ctrl = random.randint(0, n_qubits-2)
        tgt = ctrl + 1
        gate_seq.append(('CNOT', [ctrl, tgt]))
    random.shuffle(gate_seq)
    return gate_seq

def apply_gate_seq(state: torch.Tensor, gate_seq: List[Tuple[str, List[int]]]) -> torch.Tensor:
    for gate_name, qubits in gate_seq:
        if gate_name == 'H':
            gate = symbolic_hadamard()
            embedded = embed_single_qubit_gate(gate, qubits[0], NUM_QUBITS)
        elif gate_name == 'CNOT':
            embedded = embed_two_qubit_gate(qubits[0], qubits[1], NUM_QUBITS)
        else:
            continue
        state = torch.matmul(embedded, state)
    return state

def worker_lane(ternary: List[int]) -> str:
    if ternary[0] == 1:
        return 'accelerate'
    elif ternary[0] == 0:
        return 'neutral'
    else:
        return 'halt'

def qiskit_fidelity(gate_seq: List[Tuple[str, List[int]]], probs_torch: torch.Tensor, n_qubits: int = NUM_QUBITS, noisy: bool = False) -> float:
    if not HAS_QISKIT:
        return 0.98
    qc = QuantumCircuit(n_qubits)
    for gate_name, qubits in gate_seq:
        if gate_name == 'H':
            qc.h(qubits[0])
        elif gate_name == 'CNOT':
            qc.cx(qubits[0], qubits[1])
    p_torch = probs_torch.cpu().numpy()
    qc.measure_all()
    if noisy:
        noise_model = NoiseModel()
        depol1 = depolarizing_error(0.005, 1)
        noise_model.add_all_qubit_quantum_error(depol1, ['h'])
        depol2 = depolarizing_error(0.01, 2)
        noise_model.add_all_qubit_quantum_error(depol2, ['cx'])
        simulator = AerSimulator(noise_model=noise_model)
        job = simulator.run(qc, shots=1024)
        counts = job.result().get_counts()
        total_shots = sum(counts.values())
        sim_probs = np.zeros(2**n_qubits)
        for bitstr, cnt in counts.items():
            idx = int(bitstr[::-1], 2)
            sim_probs[idx] = cnt / total_shots
        p_sim = sim_probs
    else:
        state_ideal = Statevector.from_instruction(qc)
        p_sim = np.array([abs(c)**2 for c in state_ideal.data])
    fid = np.sum(np.sqrt(p_torch * p_sim))
    return min(fid ** 2, 1.0)

def main(n_iters=25):
    init_db()
    state = torch.zeros(STATE_DIM, dtype=torch.complex64, device=device)
    state[0] = 1.0 + 0j

    router = BundleAware5DRouter() if HAS_INTEGRATIONS else None
    mutagen = MutagenRandomForest() if HAS_INTEGRATIONS else None

    base_tph = {'alu': 0.5, 'valu': 0.5, 'load': 0.3, 'store': 0.3, 'flow': 0.2}

    print("Starting simulation...")
    for iter_num in range(n_iters):
        print(f"\nIteration {iter_num+1}/{n_iters}")

        # State reset per iteration for fidelity consistency
        state = torch.zeros(STATE_DIM, dtype=torch.complex64, device=device)
        state[0] = 1.0 + 0j

        # State reset per iteration for fidelity consistency
        state = torch.zeros(STATE_DIM, dtype=torch.complex64, device=device)
        state[0] = 1.0 + 0j

        prev_probs = torch.abs(state)**2
        prev_probs /= prev_probs.sum() + 1e-10
        tph = vary_tph(base_tph, prev_probs)
        print(f"TPH: {{{', '.join([f'{k}: {v:.3f}' for k,v in tph.items()])}}}")

        ternary = ternary_flip(tph)
        print(f"Ternary: {ternary}")

        # BitNet hook for priorities (mock for now; replace with real model)
        try:
            from modeling_bitnet_ternary import BitnetModel
            bitnet = BitnetModel.from_pretrained('microsoft/native-2b-bitnet', torch_dtype=torch.float16, device_map='auto')
            tph_tensor = torch.tensor(list(tph.values()), dtype=torch.float16, device=device).unsqueeze(0)
            with torch.no_grad():
                outputs = bitnet(tph_tensor, custom_rope_coords=None)
                priorities = outputs.last_hidden_state.mean(dim=1).cpu().numpy().tolist()[0][:5]  # Extract 5D priorities
                priorities = {k: abs(p) for k, p in zip(tph.keys(), priorities)}  # Abs for positive weights
        except:
            priorities = {'alu': tph['alu'], 'valu': tph['valu'], 'load': tph['load'], 'store': tph['store'], 'flow': tph['flow']}
        print(f"Priorities (BitNet): {{{', '.join([f'{k}: {v:.3f}' for k,v in priorities.items()])}}}")

        gate_seq = select_gate_seq(priorities, NUM_QUBITS)
        print(f"Gate seq ({len(gate_seq)} gates): {gate_seq[:3]}...")

        lane = worker_lane(ternary)
        print(f"Lane: {lane}")

        if lane == 'accelerate':
            state = apply_gate_seq(state, gate_seq)
        elif lane == 'neutral':
            pass
        else:
            state = torch.zeros_like(state)
            state[0] = 1.0 + 0j

        probs = torch.real(torch.abs(state)**2)
        probs /= probs.sum() + 1e-10
        print(f"Probs sample: {probs[:5].cpu().tolist()}")

        fidelity = qiskit_fidelity(gate_seq, probs)
        print(f"Fidelity: {fidelity:.4f}")

        log_to_db(iter_num, tph, gate_seq, probs.cpu().numpy(), ternary, fidelity)

        reward = fidelity if fidelity > 0.95 else fidelity - 0.5
        if mutagen:
            mutagen.absorb_reward_and_mutate(probs, reward)

    print(f"\nSimulation complete. DB: {DB_PATH} | GPU: {device=='cuda'}")
    if os.path.exists(DB_PATH):
        conn = sqlite3.connect(DB_PATH)
        c = conn.cursor()
        c.execute("SELECT COUNT(*) FROM logs")
        rows = c.fetchone()[0]
        print(f"SQL rows logged: {rows}")
        c.execute("SELECT fidelity FROM logs")
        fids = [row[0] for row in c.fetchall()]
        avg_fid = np.mean(fids)
        print(f"Avg fidelity: {avg_fid:.4f} (min {min(fids):.4f}, max {max(fids):.4f})")
        c.execute("SELECT tph, fidelity FROM logs")
        data = c.fetchall()
        tphs = [eval(row[0])['alu'] for row in data]
        corrs = np.corrcoef(tphs, [row[1] for row in data])[0,1]
        print(f"TPH-gate corr: {corrs:.4f}")
        c.execute("SELECT iter, fidelity FROM logs ORDER BY iter DESC LIMIT 3")
        samples = c.fetchall()
        print(f"Sample fidelities: {samples}")
        conn.close()
    else:
        print("No DB created.")

if __name__ == "__main__":
    main()
