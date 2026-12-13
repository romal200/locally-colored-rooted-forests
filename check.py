"""Offline clean rebuild of the Kim–Park proof, using already built Mathlib.

No package management, shell evaluation, or network access. Each invocation
creates a new directory. Existing project .olean files are excluded.
"""
from __future__ import annotations

import argparse
import concurrent.futures as futures
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MAIN = "KimPark42"
REQUIRED = {"KimPark.conjecture42", "KimPark.sharpThreshold", "KimPark.Count.valid",
            "KimPark.Rec.finiteRange", "KimPark.Rec.allDegrees",
            "KimPark.Certified.transfer", "KimPark.Rect.coefficient"}


def options():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default=shutil.which("lean"),
                   help="Path to the installed Lean 4.35.0 executable")
    p.add_argument("--packages", type=Path, default=ROOT / ".lake" / "packages",
                   help="Existing Lake packages directory, containing mathlib and its dependencies")
    p.add_argument("--jobs", type=int, default=1, help="Simultaneous Lean processes")
    p.add_argument("--out", type=Path, help="New or empty build directory")
    return p.parse_args()


def run():
    opts = options()
    if not opts.lean or opts.jobs < 1:
        raise SystemExit("Please supply an installed --lean executable and a positive --jobs count.")
    lean = str(Path(opts.lean).resolve())
    pkgs = opts.packages.resolve()
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    deps = [pkgs / p["name"] / ".lake" / "build" / "lib" / "lean"
            for p in manifest["packages"]]
    if not (deps[0] / "Mathlib" / "Analysis" / "Complex" / "CauchyIntegral.olean").is_file():
        raise SystemExit("Mathlib has not been built here. Supply --packages with the directory "
                         "containing an existing matched build of mathlib and its dependencies.")
    version = subprocess.check_output([lean, "--version"], text=True, cwd=ROOT).strip()
    if "version 4.35.0," not in version:
        raise SystemExit(f"Expected Lean 4.35.0. Found {version}")
    if opts.out is None:
        (ROOT / ".check").mkdir(exist_ok=True)
        build = Path(tempfile.mkdtemp(prefix="run-", dir=ROOT / ".check"))
    else:
        build = opts.out.resolve()
        build.mkdir(exist_ok=True, parents=True)
        if any(build.iterdir()):
            raise SystemExit("--out must name a new or empty directory.")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [build] + deps if p.is_dir())
    srcs = list((ROOT / MAIN).rglob("*.lean")) + [ROOT / (MAIN + ".lean")]
    modules = {".".join(p.relative_to(ROOT).with_suffix("").parts): p for p in srcs}
    imports = {}
    for name, src in modules.items():
        code = src.read_text(encoding="utf-8")
        names = re.findall(r"^import\s+([\w.]+)", code, re.MULTILINE)
        imports[name] = {x for x in names if x.split(".")[0] == MAIN}
        unknown = imports[name] - modules.keys()
        if unknown:
            raise SystemExit(f"Missing local imports {unknown}")
        if re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx)\b", code):
            raise SystemExit(f"Review unexpected declaration or placeholder in {name}")
    ordered = []
    while len(ordered) < len(modules):
        ready = sorted(n for n in modules if n not in ordered and imports[n].issubset(ordered))
        if not ready:
            raise SystemExit("Cyclic imports")
        ordered.extend(ready)
    reachable = {MAIN}
    for name in reversed(ordered):
        if name in reachable:
            reachable.update(imports[name])
    if reachable != set(modules):
        raise SystemExit(f"Unreferenced source files {set(modules) - reachable}")

    print(f"Build directory {build}", flush=True)
    transcript = (build / "build.txt").open("w", encoding="utf-8", newline="\n")
    def log(msg):
        print(msg, flush=True)
        print(msg, file=transcript, flush=True)

    def compile_module(name):
        src = modules[name].relative_to(ROOT)
        output = build / src.with_suffix(".olean")
        output.parent.mkdir(exist_ok=True, parents=True)
        start = time.monotonic()
        proc = subprocess.run([lean, "-s", "131072", "-o", str(output), str(src)],
                              cwd=ROOT, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
        result = proc.stdout.replace(str(ROOT), ".").strip()
        success = proc.returncode == 0 and output.is_file() and not re.search(
            r"(error:|error\(|sorryAx|declaration uses 'sorry'|PANIC|fatal error)", result)
        return success, result, time.monotonic() - start

    log(version)
    log("Mathlib pin " + manifest["packages"][0]["rev"])
    log("Fresh build of " + str(len(modules)) + " modules")
    found = {}
    started = time.monotonic()
    todo, done, live = set(modules), set(), {}
    with futures.ThreadPoolExecutor(max_workers=opts.jobs) as pool:
        while todo or live:
            for key in ordered:
                if len(live) >= opts.jobs:
                    break
                if key in todo and imports[key] <= done:
                    live[pool.submit(compile_module, key)] = key
                    todo.remove(key)
            if not live:
                raise RuntimeError("Build stalled")
            complete, _ = futures.wait(live, return_when=futures.FIRST_COMPLETED)
            for task in complete:
                key = live.pop(task)
                ok, out, elapsed = task.result()
                log(f"{'PASS' if ok else 'FAIL'} {key} ({elapsed:.1f}s)")
                if out:
                    log(out)
                if not ok:
                    raise SystemExit(f"Build failed at {key}")
                for theorem, terms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out):
                    axioms = set(terms.replace("\n", "").replace(" ", "").split(",")) - {""}
                    if axioms - ALLOWED:
                        raise SystemExit(f"Unexpected axiom for {theorem} {axioms-ALLOWED}")
                    found[theorem] = axioms
                done.add(key)
    if REQUIRED - found.keys():
        raise SystemExit(f"Missing axiom reports {REQUIRED - found.keys()}")
    log(f"PASS {len(done)} modules and {len(found)} axiom reports in {time.monotonic()-started:.1f}s")
    log("No reported theorem depends on a nonstandard axiom.")
    transcript.close()


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    run()
