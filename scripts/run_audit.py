"""End-to-end verification script for 005_Contractualism_SocialChoice_Lean4."""
from __future__ import annotations

import argparse
import pathlib
import re
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOMAIN_MODULES = [("FairnessAndSocialChoice", "ContractualismAudit.FairnessAndSocialChoice")]
ALLOWED_KERNEL_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lake() -> str:
    found = shutil.which("lake")
    if found:
        return found
    candidate = pathlib.Path.home() / ".elan" / "bin" / ("lake.exe" if sys.platform == "win32" else "lake")
    if candidate.exists():
        return str(candidate)
    raise RuntimeError("Could not locate `lake` executable")


def check_lean_axioms(lake: str) -> int:
    total = 0
    for mod, ns in DOMAIN_MODULES:
        src = (ROOT / "lean" / f"{mod}.lean").read_text(encoding="utf-8")
        no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
        no_comments = re.sub(r"--.*", "", no_block)
        if re.search(r"\bsorry\b", no_comments):
            raise AssertionError(f"`sorry` found in {mod}.lean")
        if re.search(r"\bnative_decide\b", no_comments):
            raise AssertionError(f"`native_decide` found in {mod}.lean")
        if re.search(r"^\s*axiom\b", no_comments, flags=re.M):
            raise AssertionError(f"Custom `axiom` found in {mod}.lean")
        thms = re.findall(r"^theorem\s+(\w+)", no_comments, flags=re.M)
        total += len(thms)
        script = f"import {mod}\nopen {ns}\n" + "\n".join(f"#print axioms {t}" for t in thms) + "\n"
        tmp = ROOT / f"_audit_{mod}.lean"
        try:
            tmp.write_text(script, encoding="utf-8")
            proc = subprocess.run([lake, "env", "lean", str(tmp)], cwd=ROOT, capture_output=True, text=True)
            if proc.returncode != 0:
                raise RuntimeError(f"Axiom check failed:\n{proc.stdout}\n{proc.stderr}")
            if "sorryAx" in proc.stdout or "ofReduceBool" in proc.stdout or "trustCompiler" in proc.stdout:
                raise AssertionError(f"Disallowed axiom in {mod}:\n{proc.stdout}")
            for line in proc.stdout.splitlines():
                m = re.search(r"depends on axioms: \[(.*)\]", line)
                if m:
                    axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
                    bad = axs - ALLOWED_KERNEL_AXIOMS
                    if bad:
                        raise AssertionError(f"Disallowed axioms in {mod}: {bad}")
        finally:
            if tmp.exists():
                tmp.unlink()
        print(f"[OK] {mod}.lean: {len(thms)} pure-kernel theorems verified (0 sorry, 0 custom axioms, 0 native_decide).")
    return total


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--skip-lake-build", action="store_true")
    args = parser.parse_args()
    lake = find_lake()
    if not args.skip_lake_build:
        proc = subprocess.run([lake, "build"], cwd=ROOT)
        if proc.returncode != 0:
            sys.exit(proc.returncode)
    total = check_lean_axioms(lake)
    print(f"[PASS] Full Contractualism & Social Choice audit complete ({total} pure-kernel theorems).")


if __name__ == "__main__":
    main()
