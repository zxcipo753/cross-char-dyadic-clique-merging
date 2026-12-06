"""Check local imports or replay the modulo-six witness with a prebuilt Mathlib."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory


def import_order(directory, cache, target):
    order = []
    active = set()
    done = set()

    def visit(module):
        if module in done:
            return
        if module in active:
            raise ValueError(f"Import cycle at {module}")
        active.add(module)
        source = directory / (module + ".lean")
        for dep in re.findall(r"^(?:public )?import\s+(\S+)", source.read_text(), re.MULTILINE):
            if dep.split(".")[0] == "Mathlib":
                artifact = cache.joinpath(*dep.split(".")).with_suffix(".olean")
                if not artifact.is_file():
                    raise FileNotFoundError(artifact)
            else:
                visit(dep)
        active.remove(module)
        done.add(module)
        order.append(module)

    visit(target)
    return order


def check_witness_axioms(output):
    allowed = {"propext", "Quot.sound", "Classical.choice"}
    expected = {"canonicalTable", "flagBits", "rawRealization", "marks", "collision", "pivots", "independent"}
    found = set()
    for name, axioms in re.findall(r"^'MVSixth\.Witness\.(\w+)' depends on axioms: \[([^]]*)\]$", output, re.M):
        if not set(axioms.split(", ")) <= allowed:
            raise ValueError(f"Unexpected axiom in {name}: {axioms}")
        found.add(name)
    if found != expected:
        raise ValueError(f"Witness axiom report differs from the seven declared results: {found}")


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--imports-only", action="store_true")
    args.add_argument("--all", action="store_true", help="also elaborate the historical companion modules")
    args.add_argument("--kernel-replay", action="store_true", help="also invoke leanchecker on each resulting module")
    args.add_argument("--memory", type=int, help="Lean's memory limit in MiB per elaboration")
    args.add_argument("--mathlib", type=Path, required=True, help="pinned Mathlib checkout with its cache")
    options = args.parse_args()
    root = Path(__file__).resolve().parent
    mathlib = options.mathlib.resolve()
    packages = json.loads((root / "lake-manifest.json").read_text())["packages"]
    pinned = next(p["rev"] for p in packages if p["name"] == "mathlib")
    actual = subprocess.check_output(["git", "-C", mathlib, "rev-parse", "HEAD"], text=True).strip()
    if actual != pinned:
        raise ValueError("Mathlib revision differs from the package manifest")
    cache = mathlib / ".lake/build/lib/lean"
    order = import_order(root, cache, "SixthAudit")
    print(f"{len(order)} local modules, Mathlib {actual}", flush=True)
    if options.imports_only:
        return
    if not options.all:
        order = import_order(root, cache, "SixthWitness")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    if env.get("CROSS_LEAN_BIN"):
        env["PATH"] = env["CROSS_LEAN_BIN"] + os.pathsep + env["PATH"]
    if not shutil.which("lean", path=env["PATH"]):
        raise SystemExit("Lean 4.35.0 is required on PATH or in CROSS_LEAN_BIN")
    version = subprocess.check_output(["lean", "--version"], cwd=root, env=env, text=True).strip()
    if "version 4.35.0," not in version:
        raise ValueError("Lean 4.35.0 is required")
    print(version, flush=True)
    memory = [f"-M{options.memory}"] if options.memory else []
    with TemporaryDirectory() as temp:
        paths = [temp, str(cache)]
        paths.extend(str(p) for p in sorted((mathlib / ".lake/packages").glob("*/.lake/build/lib/lean")))
        env["LEAN_PATH"] = os.pathsep.join(paths)
        for module in order:
            print("Checking", module, flush=True)
            process = subprocess.run(["lean", "-j1", *memory, "-o", str(Path(temp) / (module + ".olean")),
                                      module + ".lean"], cwd=root, env=env, text=True, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT)
            print(process.stdout, end="", flush=True)
            process.check_returncode()
            if module == "SixthWitness":
                check_witness_axioms(process.stdout)
        if options.kernel_replay:
            for module in order:
                print("Replaying", module, flush=True)
                subprocess.run(["leanchecker", "-v", module], cwd=root, env=env, check=True)
    print(f"Checked {len(order)} modules. All seven witness axiom closures passed.")


if __name__ == "__main__":
    main()
