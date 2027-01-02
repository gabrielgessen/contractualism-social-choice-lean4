"""End-to-end verification script for 005_Contractualism_SocialChoice_Lean4."""
from __future__ import annotations

import argparse
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOMAIN_MODULES = [("FairnessAndSocialChoice", "ContractualismAudit.FairnessAndSocialChoice")]
ALLOWED_KERNEL_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_PATTERNS = [
    (r"\bsorry\b", "`sorry`"),
    (r"\badmit\b", "`admit`"),
    (r"\bunsafe\b", "`unsafe`"),
    (r"\bimplemented_by\b", "`implemented_by`"),
    (r"\bextern\b", "`extern`"),
    (r"\bopaque\b", "`opaque`"),
    (r"\bnative_decide\b", "`native_decide`"),
    (r"^\s*(?:private\s+|protected\s+)?axiom\b", "custom `axiom`"),
]


def strip_lean_comments(src: str) -> str:
    """Strip Lean 4 nested `/- ... -/` block comments and `--` line comments while preserving string literals."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1
    if block_depth != 0:
        raise AssertionError("Unterminated Lean block comment detected")
    return "".join(out)


def find_lake() -> str:
    found = shutil.which("lake")
    if found:
        return found
    candidate = pathlib.Path.home() / ".elan" / "bin" / ("lake.exe" if sys.platform == "win32" else "lake")
    if candidate.exists():
        return str(candidate)
    raise RuntimeError("Could not locate `lake` executable")


def parse_print_axioms(stdout: str) -> dict[str, set[str]]:
    results: dict[str, set[str]] = {}
    pat = re.compile(
        r"'([^']+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        flags=re.S,
    )
    for m in pat.finditer(stdout):
        name = m.group(1).strip()
        body = m.group(2)
        if body is None:
            results[name] = set()
        else:
            results[name] = {a.strip() for a in body.split(",") if a.strip()}
    return results


def check_lean_axioms(lake: str) -> int:
    total = 0
    for mod, ns in DOMAIN_MODULES:
        src = (ROOT / "lean" / f"{mod}.lean").read_text(encoding="utf-8")
        no_comments = strip_lean_comments(src)

        for pat, label in FORBIDDEN_PATTERNS:
            if re.search(pat, no_comments, flags=re.M):
                raise AssertionError(f"Forbidden {label} found in {mod}.lean")

        # Audit all public/protected theorems and lemmas (private helpers are expanded inside public theorems)
        decls = re.findall(
            r"^\s*(?:protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)",
            no_comments,
            flags=re.M,
        )
        if not decls:
            raise AssertionError(f"No theorems/lemmas discovered in {mod}.lean")
        total += len(decls)

        script = f"import {mod}\nopen {ns}\n" + "\n".join(f"#print axioms {t}" for t in decls) + "\n"
        with tempfile.TemporaryDirectory(prefix=f"audit_{mod}_") as tmpdir:
            tmp = pathlib.Path(tmpdir) / f"audit_{mod}.lean"
            tmp.write_text(script, encoding="utf-8")
            proc = subprocess.run([lake, "env", "lean", str(tmp)], cwd=ROOT, capture_output=True, text=True)
            if proc.returncode != 0:
                raise RuntimeError(f"Axiom check failed for {mod}:\n{proc.stdout}\n{proc.stderr}")

        parsed = parse_print_axioms(proc.stdout)
        if len(parsed) != len(decls):
            raise AssertionError(
                f"Expected {len(decls)} #print axioms entries for {mod}, parsed {len(parsed)}.\nOutput:\n{proc.stdout}"
            )

        for full_name, axs in parsed.items():
            for ax in axs:
                if "native_decide" in ax or ax in {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"} or ax not in ALLOWED_KERNEL_AXIOMS:
                    raise AssertionError(f"Disallowed axiom `{ax}` on {full_name}")

        print(f"[OK] {mod}.lean: {len(decls)} pure-kernel theorems verified (0 sorry, 0 custom axioms, 0 native_decide).")
        for full_name, axs in parsed.items():
            short = full_name.rsplit(".", 1)[-1]
            ax_str = ", ".join(sorted(axs)) if axs else "None"
            print(f"     - {short}: [{ax_str}]")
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
