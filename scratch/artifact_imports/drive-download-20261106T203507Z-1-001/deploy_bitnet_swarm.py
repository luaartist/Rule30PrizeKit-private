#!/usr/bin/env python3
import os
import shutil
import pickle
import hashlib
from tqdm import tqdm

SOURCE_BITNET = "/root/workspace/vessel-production/Prologue/05_Scripts/governance_tokens/iter_006/microsoft_native_2B"
FLAVORS_BASE = "/root/workspace/MuonAnomalyStudy/729_FLAVOR_MATHEMATICAL_PROFILES"
TARGET_SWARM = "/root/workspace/vessel-production/Prologue/05_Scripts/governance_tokens/iter_006/BitNet_Swarm"

def generate_eeg_signature(worker_id):
    """Creates a unique start/end string mathematically tied to the flavor ID."""
    s_hash = hashlib.sha256(f"start_flavor_sig_{worker_id}".encode()).hexdigest()[:12]
    e_hash = hashlib.sha256(f"end_flavor_sig_{worker_id}".encode()).hexdigest()[:12]
    return {
        'start_point': s_hash,
        'end_point': e_hash,
        'logic_map': f"000-{worker_id:03d}",
        'signature_rumbled': False
    }

def deploy_swarm(num_clones=133):
    print(f"Deploying {num_clones} Independent Pre-Loaded Nodes into Matrix Memory Array...")
    os.makedirs(TARGET_SWARM, exist_ok=True)
    
    # Check dependencies
    if not os.path.exists(SOURCE_BITNET):
        print(f"Source Model Missing: {SOURCE_BITNET}")
        return
    if not os.path.exists(FLAVORS_BASE):
        print(f"Flavors Extract Missing: {FLAVORS_BASE}")
        return

    # To avoid thrashing the NVMe with 133 identical giant copies slowing down arbitrarily,
    # we copy them sequentially using high-buffer shutil operations.
    for i in tqdm(range(1, num_clones + 1), desc="Swarm Node Assembly", unit="worker"):
        worker_dir = os.path.join(TARGET_SWARM, f"worker_{i:03d}")
        os.makedirs(worker_dir, exist_ok=True)
        
        # 1. Map the flavor specifically (FLAVOR_001 through FLAVOR_133 mapping)
        flavor_source_name = f"FLAVOR_{i:03d}_PROFILES"
        flavor_path = os.path.join(FLAVORS_BASE, flavor_source_name)
        
        if os.path.exists(flavor_path):
            trg_flavor = os.path.join(worker_dir, flavor_source_name)
            if not os.path.exists(trg_flavor):
                shutil.copytree(flavor_path, trg_flavor)
        else:
            # Fallback if specific flavor number doesn't exist sequentially
            with open(os.path.join(worker_dir, f"MISSING_{flavor_source_name}.txt"), "w") as f:
                f.write(f"Flavor profile {i} unavailable during mapping.")
                
        # 2. Inject the unique eeg.pkl signature file
        eeg_data = generate_eeg_signature(i)
        with open(os.path.join(worker_dir, "eeg.pkl"), "wb") as f:
            pickle.dump(eeg_data, f)
            
        # 3. Clone the BitNet neutral model space inside the worker folder 
        # (This is linear RAM expansion, bypassing OS concurrency limits)
        bitnet_clone_path = os.path.join(worker_dir, "bitnet_native_2B")
        if not os.path.exists(bitnet_clone_path):
            shutil.copytree(SOURCE_BITNET, bitnet_clone_path)

    print("\nDeployment Successful!")
    print(f"Total Nodes: {num_clones}")
    print(f"Location: {TARGET_SWARM}")

if __name__ == "__main__":
    deploy_swarm()
