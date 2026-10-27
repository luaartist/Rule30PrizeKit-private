"""Content-addressed proof-carrying portable continuation cache.

Reusable entries are exact-state-bound, source-bound, accepted-only, structurally checked,
and carry embedded proof evidence. Compact summaries and external recurrent state remain
metadata and never participate in semantic acceptance.
"""
from __future__ import annotations

import base64
import hashlib
import json
from dataclasses import asdict, dataclass
from pathlib import Path, PurePosixPath
from typing import Any

SCHEMA_VERSION = "proof-continuation-cache-v1.1"


def canonical_bytes(value: Any) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def content_hash(value: Any) -> str:
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def bytes_hash(value: bytes) -> str:
    return hashlib.sha256(value).hexdigest()


def file_hash(path: str | Path) -> str:
    digest = hashlib.sha256()
    with Path(path).open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def is_sha256(value: str) -> bool:
    return isinstance(value, str) and len(value) == 64 and all(char in "0123456789abcdef" for char in value.lower())


def validate_tree_schema(tree: dict[str, Any]) -> None:
    if not isinstance(tree, dict):
        raise ValueError("serialized CertTree node must be an object")
    kind = tree.get("kind")
    common = {"kind", "stage", "modulus", "residue"}
    if kind == "leaf":
        allowed = common | {"reason"}
        if set(tree) != allowed:
            raise ValueError("leaf must contain exactly kind, stage, modulus, residue, reason")
        if tree.get("reason") not in {"oddProbe", "gmCollision"}:
            raise ValueError("unsupported terminal reason")
    elif kind in {"step1", "split2", "split4"}:
        allowed = common | {"children"}
        if set(tree) != allowed:
            raise ValueError("internal node must contain exactly kind, stage, modulus, residue, children")
        children = tree.get("children")
        expected = {"step1": 1, "split2": 2, "split4": 4}[kind]
        if not isinstance(children, list) or len(children) != expected:
            raise ValueError(f"{kind} requires exactly {expected} children")
        for child in children:
            validate_tree_schema(child)
    else:
        raise ValueError("unsupported serialized CertTree kind")
    for field in ("stage", "modulus", "residue"):
        value = tree.get(field)
        if not isinstance(value, int) or isinstance(value, bool) or value < 0:
            raise ValueError(f"tree {field} must be a natural number")
    if tree["modulus"] == 0:
        raise ValueError("tree modulus must be positive")


def tree_cost(tree: dict[str, Any]) -> tuple[int, int, int]:
    validate_tree_schema(tree)
    kind = tree.get("kind")
    stage = tree.get("stage")
    if kind == "leaf":
        return (1, 1, stage)
    children = tree.get("children")
    if kind not in {"step1", "split2", "split4"} or not isinstance(children, list):
        raise ValueError("unsupported serialized CertTree")
    expected = {"step1": 1, "split2": 2, "split4": 4}[kind]
    if len(children) != expected:
        raise ValueError(f"{kind} requires {expected} children")
    costs = [tree_cost(child) for child in children]
    return (1 + sum(cost[0] for cost in costs), sum(cost[1] for cost in costs), max([stage] + [cost[2] for cost in costs]))




def tree_to_lean(tree: dict[str, Any]) -> str:
    """Canonical one-line Lean constructor expression for the supported CertTree JSON."""
    validate_tree_schema(tree)
    kind = tree.get("kind")
    stage, modulus, residue = tree.get("stage"), tree.get("modulus"), tree.get("residue")
    if not all(isinstance(value, int) and value >= 0 for value in (stage, modulus, residue)):
        raise ValueError("tree coordinates must be natural numbers")
    if kind == "leaf":
        reason = tree.get("reason")
        if reason not in {"oddProbe", "gmCollision"}:
            raise ValueError("unsupported terminal reason")
        return f".leaf {stage} {modulus} {residue} .{reason}"
    children = tree.get("children")
    expected = {"step1": 1, "split2": 2, "split4": 4}.get(kind)
    if expected is None or not isinstance(children, list) or len(children) != expected:
        raise ValueError("unsupported or malformed serialized CertTree")
    return f".{kind} {stage} {modulus} {residue} " + " ".join(f"({tree_to_lean(child)})" for child in children)


def acceptance_expression_for(key: "ExactStateKey", tree_name: str = "smokeTree") -> str:
    if key.semantic_checker != "checkCertTree/checkLeafSem":
        raise ValueError("unsupported semantic checker")
    return f"checkCertTree checkLeafSem {tree_name} {key.modulus} {key.residue} = true"

@dataclass(frozen=True)
class ExactStateKey:
    problem: str
    stage: int
    modulus: int
    residue: int
    semantic_checker: str
    checker_source_sha256: str
    checker_module_sha256: str
    lean_version: str
    lean_commit: str
    feature_schema_sha256: str = "none"

    def validate(self) -> None:
        if not self.problem or not self.semantic_checker:
            raise ValueError("problem and semantic_checker are required")
        if min(self.stage, self.modulus, self.residue) < 0 or self.modulus == 0:
            raise ValueError("invalid natural-number state coordinates")
        if not is_sha256(self.checker_source_sha256) or not is_sha256(self.checker_module_sha256):
            raise ValueError("checker source and module hashes must be hexadecimal SHA-256")
        if not self.lean_version or not self.lean_commit:
            raise ValueError("Lean version and commit are required")

    @property
    def key_id(self) -> str:
        self.validate()
        return content_hash({"schema": SCHEMA_VERSION, "state": asdict(self)})


@dataclass(frozen=True)
class EvidenceFile:
    role: str
    path: str
    sha256: str

    @classmethod
    def from_path(cls, role: str, path: str | Path, base: str | Path | None = None) -> "EvidenceFile":
        path = Path(path).resolve()
        shown = PurePosixPath(*path.relative_to(Path(base).resolve()).parts).as_posix() if base else path.as_posix()
        return cls(role=role, path=shown, sha256=file_hash(path))


@dataclass(frozen=True)
class StructuralCost:
    node_count: int
    leaf_count: int
    max_stage: int

    def validate(self) -> None:
        if self.node_count < 1 or self.leaf_count < 1 or self.max_stage < 0:
            raise ValueError("structural costs must be nonnegative with at least one node and leaf")
        if self.leaf_count > self.node_count:
            raise ValueError("leaf count cannot exceed node count")

    @property
    def rank_tuple(self) -> tuple[int, int, int]:
        self.validate()
        return (self.node_count, self.leaf_count, self.max_stage)


@dataclass(frozen=True)
class VerificationCost:
    evaluation_ms: int
    theorem_ms: int

    @property
    def total_ms(self) -> int:
        return self.evaluation_ms + self.theorem_ms

    def validate(self) -> None:
        if self.evaluation_ms < 0 or self.theorem_ms < 0:
            raise ValueError("verification durations cannot be negative")


@dataclass(frozen=True)
class AcceptedContinuation:
    state_key_id: str
    exact_state: dict[str, Any]
    checker_source_sha256: str
    candidate_name: str
    tree: dict[str, Any]
    theorem_name: str
    acceptance_expression: str
    checker_boolean: bool
    status: str
    structural_cost: StructuralCost
    verification_cost: VerificationCost
    evidence: tuple[EvidenceFile, ...]
    embedded_evidence_b64: dict[str, str]
    toolchain: dict[str, str]
    generation: dict[str, Any]
    recurrent_metadata: dict[str, Any] | None = None

    def validate(self) -> None:
        if self.status != "accepted" or self.checker_boolean is not True:
            raise ValueError("only exact accepted continuations may enter the reusable cache")
        if not is_sha256(self.state_key_id) or not is_sha256(self.checker_source_sha256):
            raise ValueError("continuation requires exact state/checker hashes")
        try:
            key = ExactStateKey(**self.exact_state)
        except (TypeError, ValueError) as error:
            raise ValueError("continuation exact_state is invalid") from error
        key.validate()
        if key.key_id != self.state_key_id or key.checker_source_sha256 != self.checker_source_sha256:
            raise ValueError("continuation exact state, state key, and checker source are not bound")
        expected_acceptance = acceptance_expression_for(key)
        if self.acceptance_expression != expected_acceptance:
            raise ValueError("acceptance expression was not derived from the exact state")
        if not self.candidate_name or not self.theorem_name or not self.tree:
            raise ValueError("candidate, theorem name, and serialized tree are required")
        if (self.tree.get("stage"), self.tree.get("modulus"), self.tree.get("residue")) != (key.stage, key.modulus, key.residue):
            raise ValueError("continuation tree root does not match its exact state")
        self.structural_cost.validate()
        self.verification_cost.validate()
        measured = tree_cost(self.tree)
        if measured != self.structural_cost.rank_tuple:
            raise ValueError(f"declared structural cost {self.structural_cost.rank_tuple} differs from tree {measured}")
        role_list = [item.role for item in self.evidence]
        if len(role_list) != len(set(role_list)):
            raise ValueError("evidence roles must be unique")
        evidence_by_role = {item.role: item for item in self.evidence}
        required = {"lean_theorem", "theorem_stdout", "theorem_stderr", "checker_source_snapshot", "checker_module"}
        if not required.issubset(evidence_by_role):
            raise ValueError(f"missing proof provenance roles: {sorted(required - set(evidence_by_role))}")
        if any(not is_sha256(item.sha256) for item in self.evidence):
            raise ValueError("all evidence files require hexadecimal SHA-256 hashes")
        if evidence_by_role["checker_source_snapshot"].sha256 != self.checker_source_sha256:
            raise ValueError("checker source snapshot is not bound to the exact state")
        if self.toolchain.get("checker_source_snapshot_sha256") != self.checker_source_sha256:
            raise ValueError("toolchain source snapshot hash mismatch")
        if evidence_by_role["checker_module"].sha256 != key.checker_module_sha256:
            raise ValueError("checker module evidence is not bound to the exact state")
        if self.toolchain.get("checker_module_sha256") != key.checker_module_sha256:
            raise ValueError("toolchain checker module hash mismatch")
        if self.toolchain.get("lean_version") != key.lean_version or self.toolchain.get("lean_commit") != key.lean_commit:
            raise ValueError("Lean toolchain identity is not bound to the exact state")
        for role in ("lean_theorem", "theorem_stdout", "theorem_stderr"):
            if role not in self.embedded_evidence_b64:
                raise ValueError(f"missing embedded evidence: {role}")
            raw = base64.b64decode(self.embedded_evidence_b64[role], validate=True)
            if bytes_hash(raw) != evidence_by_role[role].sha256:
                raise ValueError(f"embedded evidence hash mismatch: {role}")
        theorem_text = base64.b64decode(self.embedded_evidence_b64["lean_theorem"]).decode("utf-8")
        stdout_text = base64.b64decode(self.embedded_evidence_b64["theorem_stdout"]).decode("utf-8")
        expected_definition = f"def smokeTree : CertTree := {tree_to_lean(self.tree)}"
        if expected_definition not in theorem_text:
            raise ValueError("embedded Lean definition does not match serialized continuation tree")
        if self.theorem_name not in theorem_text or expected_acceptance not in theorem_text:
            raise ValueError("embedded theorem does not contain the key-derived acceptance theorem")
        if "by\n  decide" not in theorem_text or "\naxiom " in theorem_text or "sorry" in theorem_text:
            raise ValueError("embedded theorem is not a no-hypothesis decide proof")
        if self.theorem_name not in stdout_text or "depends on axioms:" not in stdout_text:
            raise ValueError("embedded theorem stdout lacks its axiom report")

    @property
    def continuation_id(self) -> str:
        self.validate()
        payload = asdict(self)
        payload.pop("verification_cost")  # timings are observations, not semantic identity
        return content_hash({"schema": SCHEMA_VERSION, "continuation": payload})

    @property
    def rank_tuple(self) -> tuple[int, int, int, str]:
        return (*self.structural_cost.rank_tuple, self.continuation_id)


class SourceMismatchError(ValueError):
    pass


class ProofContinuationCache:
    def __init__(self, checker_source_sha256: str, checker_module_sha256: str, lean_version: str, lean_commit: str, *, recurrent_metadata: dict[str, Any] | None = None):
        if not is_sha256(checker_source_sha256) or not is_sha256(checker_module_sha256):
            raise ValueError("checker source and module hashes must be hexadecimal SHA-256")
        if not lean_version or not lean_commit:
            raise ValueError("Lean version and commit are required")
        self.checker_source_sha256 = checker_source_sha256
        self.checker_module_sha256 = checker_module_sha256
        self.lean_version = lean_version
        self.lean_commit = lean_commit
        self.recurrent_metadata = recurrent_metadata
        self._entries: dict[str, dict[str, AcceptedContinuation]] = {}

    def put(self, key: ExactStateKey, continuation: AcceptedContinuation, *, evidence_base: str | Path | None = None) -> str:
        key.validate()
        continuation.validate()
        expected_build = (self.checker_source_sha256, self.checker_module_sha256, self.lean_version, self.lean_commit)
        key_build = (key.checker_source_sha256, key.checker_module_sha256, key.lean_version, key.lean_commit)
        if key_build != expected_build or continuation.checker_source_sha256 != self.checker_source_sha256:
            raise SourceMismatchError("state or continuation was produced for a different semantic checker build")
        if continuation.state_key_id != key.key_id or continuation.exact_state != asdict(key):
            raise ValueError("continuation is bound to a different exact state key")
        root = continuation.tree
        if (root.get("stage"), root.get("modulus"), root.get("residue")) != (key.stage, key.modulus, key.residue):
            raise ValueError("continuation tree root does not match exact state coordinates")
        if evidence_base is not None:
            errors = verify_evidence_files(continuation, base=evidence_base)
            if errors:
                raise ValueError("evidence verification failed: " + ",".join(errors))
        continuation_id = continuation.continuation_id
        bucket = self._entries.setdefault(key.key_id, {})
        if continuation_id not in bucket:  # first observation wins; rank never depends on insertion history
            bucket[continuation_id] = continuation
        return continuation_id

    def lookup(self, key: ExactStateKey, *, current_checker_source_path: str | Path, current_checker_module_path: str | Path, lean_version: str, lean_commit: str) -> list[AcceptedContinuation]:
        key.validate()
        current_build = (file_hash(current_checker_source_path), file_hash(current_checker_module_path), lean_version, lean_commit)
        expected_build = (self.checker_source_sha256, self.checker_module_sha256, self.lean_version, self.lean_commit)
        key_build = (key.checker_source_sha256, key.checker_module_sha256, key.lean_version, key.lean_commit)
        if current_build != expected_build or key_build != expected_build:
            raise SourceMismatchError("cache invalidated because the current semantic checker build changed")
        return sorted(self._entries.get(key.key_id, {}).values(), key=lambda item: item.rank_tuple)

    def best(self, key: ExactStateKey, **current_build: Any) -> AcceptedContinuation | None:
        values = self.lookup(key, **current_build)
        return values[0] if values else None

    def to_dict(self) -> dict[str, Any]:
        groups = []
        for key_id in sorted(self._entries):
            entries = self._entries[key_id]
            groups.append({"key_id": key_id, "continuations": [asdict(entries[item]) | {"continuation_id": item} for item in sorted(entries)]})
        payload = {"schema_version": SCHEMA_VERSION, "checker_source_sha256": self.checker_source_sha256, "checker_module_sha256": self.checker_module_sha256, "lean_version": self.lean_version, "lean_commit": self.lean_commit, "recurrent_metadata": self.recurrent_metadata, "groups": groups}
        return payload | {"payload_sha256": content_hash(payload)}

    def save(self, path: str | Path) -> None:
        Path(path).write_text(json.dumps(self.to_dict(), indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")

    @classmethod
    def load(cls, path: str | Path, *, evidence_base: str | Path | None = None) -> "ProofContinuationCache":
        raw = json.loads(Path(path).read_text(encoding="utf-8"))
        claimed_payload = raw.pop("payload_sha256")
        if content_hash(raw) != claimed_payload:
            raise ValueError("cache payload hash mismatch")
        if raw.get("schema_version") != SCHEMA_VERSION:
            raise ValueError("unsupported cache schema")
        cache = cls(raw["checker_source_sha256"], raw["checker_module_sha256"], raw["lean_version"], raw["lean_commit"], recurrent_metadata=raw.get("recurrent_metadata"))
        for group in raw["groups"]:
            for item in group["continuations"]:
                claimed_id = item.pop("continuation_id")
                item["structural_cost"] = StructuralCost(**item["structural_cost"])
                item["verification_cost"] = VerificationCost(**item["verification_cost"])
                item["evidence"] = tuple(EvidenceFile(**evidence) for evidence in item["evidence"])
                continuation = AcceptedContinuation(**item)
                if continuation.state_key_id != group["key_id"]:
                    raise ValueError("serialized group/state-key mismatch")
                if continuation.continuation_id != claimed_id:
                    raise ValueError("continuation content hash mismatch")
                if evidence_base is not None:
                    errors = verify_evidence_files(continuation, base=evidence_base)
                    if errors:
                        raise ValueError("evidence verification failed: " + ",".join(errors))
                cache._entries.setdefault(group["key_id"], {})[claimed_id] = continuation
        return cache

    def entry_count(self) -> int:
        return sum(len(entries) for entries in self._entries.values())

    def group_count(self) -> int:
        return len(self._entries)


def resolve_portable_path(base: str | Path, portable_path: str) -> Path:
    pure = PurePosixPath(portable_path)
    if pure.is_absolute() or not pure.parts or any(part in {"", ".", ".."} for part in pure.parts) or ":" in pure.parts[0] or "\\" in portable_path:
        raise ValueError("evidence path must be a confined relative POSIX path")
    resolved_base = Path(base).resolve()
    resolved = resolved_base.joinpath(*pure.parts).resolve()
    try:
        resolved.relative_to(resolved_base)
    except ValueError as error:
        raise ValueError("evidence path escapes bundle root") from error
    return resolved


def verify_evidence_files(continuation: AcceptedContinuation, *, base: str | Path) -> list[str]:
    errors = []
    for item in continuation.evidence:
        path = resolve_portable_path(base, item.path)
        if not path.is_file():
            errors.append(f"missing:{item.role}:{item.path}")
        elif file_hash(path) != item.sha256:
            errors.append(f"hash_mismatch:{item.role}:{item.path}")
    return errors
