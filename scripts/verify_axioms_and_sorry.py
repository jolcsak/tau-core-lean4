#!/usr/bin/env python3
"""
Automated Zero-Sorry & Standard-Axiom Audit for tau-core-lean4.

Runs `lake build` and `lake env lean TauCore/AxiomAudit.lean`, scans all
Lean sources for forbidden escapes (`sorry`, `admit`, `native_decide`,
custom `axiom` declarations), asserts that every audited theorem depends
strictly on Lean's standard axioms {propext, Classical.choice, Quot.sound},
and writes a deterministic `audit_report.json` with SHA-256 digest.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
from pathlib import Path
from typing import Dict, List, Set

ALLOWED_AXIOMS: Set[str] = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_TOKENS = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("custom_axiom_decl", re.compile(r"(?m)^\s*(?:private\s+|protected\s+|local\s+)?axiom\b")),
    ("sorryAx", re.compile(r"\bsorryAx\b")),
)


def strip_lean_comments(src: str) -> str:
    """Strip `--` line comments and nested `/- ... -/` block comments."""
    out: List[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def find_lean_env() -> Dict[str, str]:
    env = os.environ.copy()
    elan_bin = os.path.join(os.path.expanduser("~"), ".elan", "bin")
    if os.path.isdir(elan_bin) and elan_bin not in env.get("PATH", ""):
        env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")
    return env


def run_cmd(cmd: List[str], cwd: Path, env: Dict[str, str]) -> subprocess.CompletedProcess:
    proc = subprocess.run(cmd, cwd=str(cwd), env=env, text=True, capture_output=True)
    if proc.returncode != 0:
        raise RuntimeError(
            f"Command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc


def main() -> None:
    repo_root = Path(__file__).resolve().parent.parent
    lean_files = sorted(
        [repo_root / "TauCore.lean"] + list((repo_root / "TauCore").glob("*.lean"))
    )
    assert len(lean_files) >= 6, f"Expected >= 6 Lean files, found {len(lean_files)}"

    # 1. Source scan for forbidden constructs & hardcoded absolute home paths
    file_hashes: Dict[str, str] = {}
    for lf in lean_files:
        raw = lf.read_text(encoding="utf-8")
        assert "/Users/" not in raw, f"Hardcoded /Users/ path in {lf.name}"
        file_hashes[str(lf.relative_to(repo_root))] = hashlib.sha256(raw.encode("utf-8")).hexdigest()[:16]
        if lf.name == "AxiomAudit.lean":
            continue
        code = strip_lean_comments(raw)
        for label, pat in FORBIDDEN_TOKENS:
            m = pat.search(code)
            assert m is None, f"Forbidden token `{label}` found in {lf.name}: {m.group(0)}"

    # 2. Check no hardcoded /Users/ across scripts/docs/CI
    for rel in ["README.md", "THEOREM_MAP.md", "Makefile", "CITATION.cff", "lakefile.toml"]:
        p = repo_root / rel
        if p.exists():
            assert "/Users/" not in p.read_text(encoding="utf-8"), f"Hardcoded /Users/ in {rel}"

    env = find_lean_env()

    # 3. Full `lake build` with zero errors & warnings check
    build_proc = run_cmd(["lake", "build"], repo_root, env)
    combined_build = (build_proc.stdout + "\n" + build_proc.stderr).strip()
    assert "warning:" not in combined_build.lower(), f"Build emitted warnings:\n{combined_build}"

    # 4. Inspect expected theorems from AxiomAudit.lean and run `lake env lean`
    audit_file = repo_root / "TauCore" / "AxiomAudit.lean"
    expected_theorems = re.findall(r"(?m)^#print\s+axioms\s+(\S+)\s*$", audit_file.read_text(encoding="utf-8"))
    assert len(expected_theorems) >= 70, f"Expected >= 70 audited theorems, got {len(expected_theorems)}"

    audit_proc = run_cmd(["lake", "env", "lean", "TauCore/AxiomAudit.lean"], repo_root, env)
    combined_audit = audit_proc.stdout + "\n" + audit_proc.stderr
    assert "warning:" not in combined_audit.lower(), f"AxiomAudit emitted warnings:\n{combined_audit}"

    # Parse every `'thm' depends on axioms: [...]` and `'thm' does not depend on any axioms`
    dep_pat = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]+)\]")
    zero_pat = re.compile(r"'([^']+)'\s+does not depend on any axioms")

    theorem_axioms: Dict[str, List[str]] = {}
    for m in dep_pat.finditer(combined_audit):
        thm = m.group(1)
        axs = sorted(a.strip() for a in m.group(2).split(",") if a.strip())
        bad = set(axs) - ALLOWED_AXIOMS
        assert not bad, f"Theorem `{thm}` depends on non-standard axioms: {sorted(bad)}"
        theorem_axioms[thm] = axs
    for m in zero_pat.finditer(combined_audit):
        theorem_axioms[m.group(1)] = []

    missing = [t for t in expected_theorems if t not in theorem_axioms]
    assert not missing, f"Missing #print axioms output for: {missing}"

    all_used_axioms = sorted({ax for axs in theorem_axioms.values() for ax in axs})
    zero_axiom_count = sum(1 for axs in theorem_axioms.values() if not axs)

    report = {
        "schema_version": "tau-core-lean4.audit.v1",
        "lean_toolchain": (repo_root / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "audited_theorem_count": len(theorem_axioms),
        "zero_axiom_theorem_count": zero_axiom_count,
        "allowed_standard_axioms": sorted(ALLOWED_AXIOMS),
        "observed_axioms_union": all_used_axioms,
        "zero_sorry": True,
        "zero_native_decide": True,
        "zero_custom_axioms": True,
        "zero_build_warnings": True,
        "source_file_sha256_16": file_hashes,
        "theorems": {k: theorem_axioms[k] for k in expected_theorems},
    }
    canonical = json.dumps(report, sort_keys=True, separators=(",", ":")).encode("utf-8")
    report["report_sha256_16"] = hashlib.sha256(canonical).hexdigest()[:16]

    out_path = repo_root / "audit_report.json"
    out_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        f"[LEAN4 AUDIT PASS] theorems={len(theorem_axioms)} "
        f"(zero_axiom={zero_axiom_count}) axioms={all_used_axioms} "
        f"sha256_16={report['report_sha256_16']}"
    )


if __name__ == "__main__":
    main()
