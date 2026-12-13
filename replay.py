"""Replay the proof terms of the two final theorems and all dependencies.

Run after check.py. Supply the output directory printed by that script.
All tools are local. The export can be large, so it stays in the build tree.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
THEOREMS = ["KimPark.conjecture42", "KimPark.sharpThreshold"]


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, default=shutil.which("lean"))
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake" / "packages")
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--checker", choices=["both", "lean", "nanoda"], default="both")
    args = parser.parse_args()
    if not args.lean:
        raise SystemExit("Supply the path to the installed Lean executable.")
    lean = args.lean.resolve()
    work = args.build.resolve()
    if not (work / "KimPark42.olean").is_file():
        raise SystemExit("The supplied build directory has no compiled KimPark42 module.")
    env = os.environ.copy()
    deps = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    paths = [args.packages.resolve() / d["name"] / ".lake" / "build" / "lib" / "lean"
             for d in deps]
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [work] + paths if p.is_dir())

    def tool(name):
        sibling = lean.with_name(name + lean.suffix)
        if sibling.is_file():
            return str(sibling)
        alt = shutil.which(name)
        if alt is None:
            raise SystemExit(f"Cannot find local executable {name}")
        return alt

    dest = work / "KimPark42.ndjson"
    log_file = (work / "replay.txt").open("w", encoding="utf-8", newline="\n")
    def report(text):
        print(text, flush=True)
        print(text, file=log_file, flush=True)

    report("Exporting " + ", ".join(THEOREMS) + " with their transitive dependencies")
    start = time.monotonic()
    with dest.open("wb") as output:
        subprocess.run([tool("leanexport"), "KimPark42", "--", *THEOREMS],
                       cwd=work, env=env, stdout=output, check=True)
    digest = hashlib.sha256()
    with dest.open("rb") as inp:
        for chunk in iter(lambda: inp.read(2**20), b""):
            digest.update(chunk)
    report(f"Export size {dest.stat().st_size} bytes, SHA-256 {digest.hexdigest()}")

    def verify(name, arguments, success):
        report(f"Running {name}")
        before = time.monotonic()
        proc = subprocess.run([tool(name), *arguments], cwd=work, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              encoding="utf-8", errors="replace")
        report(proc.stdout.strip())
        if proc.returncode or not all(s in proc.stdout for s in success):
            raise SystemExit(f"Replay failed or did not confirm success using {name}")
        report(f"PASS {name} ({time.monotonic()-before:.1f}s)")

    if args.checker in {"both", "nanoda"}:
        config = {
            "export_file_path": dest.name,
            "permitted_axioms": AXIOMS,
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_declars": THEOREMS,
            "pp_to_stdout": True,
            "print_success_message": True,
        }
        config_file = work / "nanoda.json"
        config_file.write_text(json.dumps(config, indent=2), encoding="utf-8")
        verify("nanoda_bin", [config_file.name], ["declarations with no errors", *THEOREMS])
    if args.checker in {"both", "lean"}:
        verify("leanchecker", ["--from-export", dest.name],
               ["Lean default kernel accepts the solution"])
    report(f"Finished in {time.monotonic()-start:.1f}s")
    log_file.close()


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    run()
