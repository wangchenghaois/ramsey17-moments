"""Build the direct proof in a fresh directory and enforce the axiom budget."""
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SHARED = ROOT.parent / "full"
MODULES = ("Model", "Bridge", "Differences", "Boxes", "Scores", "ScoreBridge",
           "Twists", "LocalTriple", "Network", "CloseForm", "PureMoment")
TARGETS = {"lower", "sixth_formula", "boundary", "separated", "rational_sixth",
           "scaled_low", "scaled_sixth"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    env = dict(os.environ, LEAN_PATH=".")
    lean = os.environ.get("LEAN", "lean")
    with tempfile.TemporaryDirectory(prefix="ramsey-lean-") as name:
        stage = Path(name)
        shutil.copyfile(ROOT / "lean-toolchain", stage / "lean-toolchain")

        def run(*args):
            result = subprocess.run([lean, *args], cwd=stage, env=env, text=True,
                                    encoding="utf-8", stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            return result.stdout

        if "version 4.26.0," not in run("--version"):
            raise RuntimeError("Use Lean 4.26.0")
        for module in MODULES:
            src = (SHARED if module in ("Model", "Bridge") else ROOT) / (module + ".lean")
            shutil.copyfile(src, stage / src.name)
            print(f"Checking {src.name}", flush=True)
            out = run("-s65536", "-o", module + ".olean", src.name)
            if module == "PureMoment":
                found = set()
                for theorem, deps in re.findall(
                        r"'Ramsey17\.Parity\.(\w+)' depends on axioms: \[([^\]]*)\]", out):
                    unexpected = {s.strip() for s in deps.split(",")} - ALLOWED
                    if unexpected:
                        raise RuntimeError(f"{theorem}: unexpected axioms {unexpected}")
                    found.add(theorem)
                if TARGETS - found:
                    raise RuntimeError(f"Missing axiom reports: {TARGETS - found}")
    print("Clean build passed. All seven target reports contain only allowed axioms.")


if __name__ == "__main__":
    main()
