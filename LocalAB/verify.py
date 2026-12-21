#!/usr/bin/env python3
"""Check the archive or rebuild the proof with Lean and the pinned Mathlib."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CERT = HERE / "Certificates"
REVIEW = HERE / "Review"
PIN = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DEPENDENCIES = "PASS. All project dependencies checked."
REPLAY = "PASS. Lean kernel replay completed."

def require(ok, message):
    if not ok:
        raise ValueError(message)

def read(path):
    return path.read_text(encoding="utf-8")

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def graph():
    names = read(HERE / "modules.txt").splitlines()
    require(len(names) == 990 and len(set(n.casefold() for n in names)) == len(names),
            "Expected 990 distinct project modules")
    modules, external = {}, set()
    for n in names:
        require(re.fullmatch(r"\w+", n), f"Invalid module name {n}")
        src = HERE / "src" / (n + ".lean")
        code = read(src)
        require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b", code),
                f"Unsupported proof token in {src}")
        for line in code.splitlines():
            if line.lstrip().startswith("import "):
                require(re.fullmatch(r"import [\w.]+", line), f"Unexpected import in {src}")
                dep = line.split()[1]
                if dep.startswith("Mathlib."):
                    external.add(dep)
                else:
                    require(dep in modules, f"Missing or out-of-order module {dep} in {n}")
        modules[n] = src
    require(set((HERE / "src").glob("*.lean")) == set(modules.values()), "Unexpected sources")
    return modules, external

def check_files():
    for line in read(HERE / "SHA256SUMS").splitlines():
        h, name = line.split("  ", 1)
        require(digest(HERE / name) == h, f"Changed file {name}")
    print("Archive hashes verified.", flush=True)

def validate_dependencies(directory, modules, new):
    deps = read(directory / "dependencies.log").splitlines()
    require(len(deps) == 5 and deps[0] == f"Modules inspected {len(modules)}"
            and deps[-1] == DEPENDENCIES, "Incomplete dependency audit")
    require(re.fullmatch(r"Safe entries inspected [1-9]\d*", deps[1]), "Empty project audit")
    require(deps[3].startswith("Axioms #[") and deps[3].endswith("]") and
            set(deps[3][9:-1].split(", ")) <= AXIOMS, "Unexpected project axiom")
    seen = []
    count = 0
    for line in read(directory / "axioms.log").splitlines():
        if line.startswith("Module "):
            seen.append(line[7:])
            continue
        m = re.fullmatch(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[(.+)\])", line)
        require(m and seen, f"Unexpected audit output: {line}")
        require(not m[2] or set(m[2].split(", ")) <= AXIOMS, f"Unexpected dependency: {line}")
        count += 1
    require(seen == list(new) and count > 0 and deps[2] == f"Public entries in new modules {count}",
            "Incomplete public axiom report")


LOCAL = ("theoremA", "theoremB", "theoremA_scalar", "theoremB_scalar", "theoremB_fibre",
         "theoremB_scalar_fibre", "theoremB_patch", "theoremB_scalar_patch")

def validate_local(directory):
    text = read(directory / "statements.txt")
    log = read(directory / "local-dependencies.log").splitlines()
    for name in LOCAL:
        full = "OnePatch.Physical.Geometry.Contour.LocalAtlas." + name
        require("'" + full + "' depends on axioms" in text, f"Missing theorem {name}")
        require("PASS " + full in log, f"Missing local check for {name}")
    require(log[-1:] == ["PASS. Local proof dependencies verified."], "Local dependency check failed")
    print(log[-1])

def validate(directory, modules, new, order):
    validate_local(directory)
    require(read(directory / "modules.txt") == order, "Module order changed")
    replay = read(directory / "replay.log")
    require(replay.splitlines()[-1:] == [REPLAY] and
            re.findall(r"^Input (\w+) ", replay, re.M) == list(modules),
            "Incomplete kernel replay")
    validate_dependencies(directory, modules, new)
    print(read(directory / "dependencies.log").strip())
    print("\n".join(replay.splitlines()[-4:]))


def environment(external):
    ml = Path(os.environ.get("MATHLIB_DIR", HERE.parent / "mathlib")).expanduser().resolve()
    require((ml / "lean-toolchain").is_file(), "Set MATHLIB_DIR to the pinned, built Mathlib checkout")
    require(read(ml / "lean-toolchain").strip() == read(HERE / "lean-toolchain").strip()
            == "leanprover/lean4:v4.19.0", "Expected Lean 4.19.0")
    require(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ml, text=True).strip() == PIN,
            f"Expected Mathlib revision {PIN}")
    for mod in sorted(external):
        obj = ml / ".lake/build/lib/lean" / (mod.replace(".", "/") + ".olean")
        require(obj.is_file(), f"Build {mod} in {ml} first")
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    elan = ml.parent / ".elan"
    if elan.is_dir():
        env.update(ELAN_HOME=str(elan), PATH=str(elan / "bin") + os.pathsep + env["PATH"])
    # Lake's search path is relative to the checkout. Use only the local certificate directory for project objects.
    for key in ("LEAN_PATH", "PATH"):
        env[key] = subprocess.check_output(["lake", "env", "printenv", key], text=True,
                                           cwd=ml, env=env).strip()
    env["LEAN_PATH"] = str(CERT) + os.pathsep + env["LEAN_PATH"]
    version = subprocess.check_output(["lean", "--version"], cwd=ml, env=env, text=True).strip()
    require("version 4.19.0," in version, f"Unexpected toolchain {version}")
    print(f"{version}\nMathlib {PIN}", flush=True)
    return {"cwd": ml, "env": env}




def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", nargs="?", default="check",
                        choices=("check", "prereqs", "build", "replay"))
    mode = parser.parse_args().mode
    check_files()
    modules, external = graph()
    new = list(modules)[967:]
    order = read(HERE / "modules.txt")
    if mode == "check":
        validate(HERE / "Verification", modules, new, order)
        print("Checked stored reports only. No Lean process was launched.")
        return
    settings = environment(external)
    if mode == "prereqs":
        print("Toolchain and direct Mathlib imports verified.")
        return
    lean = ["lean", "-j3", "-DwarningAsError=true"]
    CERT.mkdir(exist_ok=True)
    for i, (n, src) in enumerate(modules.items(), 1):
        obj = CERT / (n + ".olean")
        if mode == "build":
            print(f"Compiling {n} ({i}/{len(modules)})", flush=True)
            subprocess.run([*lean, f"--root={HERE / 'src'}", "-o", obj, src], check=True, **settings)
        require(obj.is_file(), f"Missing {obj}. Run build first.")

    def run(*args):
        proc = subprocess.run([*lean, *args], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, **settings)
        if proc.returncode or re.search(r"PANIC|uncaught exception|error:", proc.stdout):
            sys.stderr.write(proc.stdout[-5000:])
            raise ValueError(f"Lean failed on {args[0]}")
        return proc.stdout

    print("Checking the theorem statement and dependencies", flush=True)
    run(REVIEW / "Examples.lean")
    statements = run(REVIEW / "Statements.lean")
    local = run("--run", REVIEW / "LocalDependencies.lean")
    (CERT / "local-dependencies.log").write_text(local, encoding="utf-8")
    lines = run("--run", REVIEW / "Dependencies.lean", "967", *modules).splitlines(True)
    (CERT / "modules.txt").write_text(order, encoding="utf-8")
    (CERT / "statements.txt").write_text(statements, encoding="utf-8")
    (CERT / "axioms.log").write_text("".join(lines[:-5]), encoding="utf-8")
    (CERT / "dependencies.log").write_text("".join(lines[-5:]), encoding="utf-8")
    validate_dependencies(CERT, modules, new)
    print("Replaying the project with the Lean kernel", flush=True)
    (CERT / "replay.log").write_text(run("--run", HERE / "Replay.lean", *modules), encoding="utf-8")
    validate(CERT, modules, new, order)
    check_files()

if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as err:
        sys.exit(str(err))
