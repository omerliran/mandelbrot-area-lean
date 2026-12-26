"""Reconstruct the exceptional-area proof from the locked public inputs."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
from urllib.parse import urlencode
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FINAL = ("FiniteTransfer", "AreaBridge", "ZeroExceptional")


def straightening(project, local):
    path = HERE.parent / "straightening" / "replay.py"
    spec = importlib.util.spec_from_file_location("fixed_inputs", path)
    fixed = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fixed)
    # The joint Lake checkout supplies the pinned Mathlib dependency.
    fixed.ROOT = project
    return fixed.render(local)


def boundary_source(row, local):
    name = row["name"]
    if not name.endswith(".lean") or Path(name).name != name:
        raise ValueError(f"Invalid shared path {name}")
    size = row["bytes"]
    if local is None:
        query = urlencode({"path": name})
        url = f"https://sciencejournal.ai/api/v1/filesets/{row['fileset']}/file?{query}"
        with urlopen(url, timeout=90) as stream:
            data = stream.read(size + 1)
    else:
        data = (local / name).read_bytes()
    if len(data) != size or hashlib.sha256(data).hexdigest() != row["sha256"]:
        raise ValueError(f"Wrong size or digest for {name}")
    return data.decode("utf-8")


def sources(project, local):
    manifest = json.loads((HERE / "boundary.json").read_text(encoding="utf-8"))
    expected = manifest["checker"]["toolchain"]
    if (project / "lean-toolchain").read_text().strip() != expected:
        raise ValueError(f"Expected {expected} in {project}")
    yield from straightening(project, local).items()
    first = "OrbitWitness.B00"
    yield first, (HERE / "OrbitWitness/B00.lean").read_text(encoding="utf-8")
    previous = first
    for index, row in enumerate(manifest["files"], 1):
        body = boundary_source(row, local)
        name = f"OrbitWitness.B{index:02d}"
        yield name, (f"import {previous}\nnamespace OrbitWitness\n\n"
                     + body + "\n\nend OrbitWitness\n")
        previous = name
    last = (HERE / "OrbitWitness/B14.lean").read_text(encoding="utf-8")
    if not last.startswith(f"import {previous}\n") or manifest["theorem"] not in last:
        raise ValueError("Unexpected terminal boundary module")
    yield "OrbitWitness.B14", last
    for name in FINAL:
        yield name, (HERE / f"{name}.lean").read_text(encoding="utf-8")


def module_path(name):
    return Path(*name.split("."))


def prepare(output, units):
    output.mkdir(mode=0o700)
    for name, text in units.items():
        path = output / module_path(name).with_suffix(".lean")
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(text.encode("utf-8"))


def compile_and_check(output, units, threads, replay):
    env = os.environ.copy()
    if not env.get("LEAN_PATH"):
        raise RuntimeError("Run the script under lake env in the restored project")
    paths = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(output), *paths])
    lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
    for name in units:
        path = module_path(name)
        options = [f"-j{threads}"]
        if name in FINAL:
            options.extend(["-DautoImplicit=false", "-DwarningAsError=true"])
        elif not name.startswith("OrbitWitness."):
            options.extend(["-DmaxHeartbeats=4500000", "-DmaxRecDepth=6000"])
        print(f"Compiling {name}", flush=True)
        subprocess.run([lean / "lean", *options, "-o", path.with_suffix(".olean"),
                        path.with_suffix(".lean")], cwd=output, env=env, check=True)
    if replay:
        modules = [name for name in units if name != "Matched"]
        subprocess.run([lean / "leanchecker", "-v", *modules],
                       cwd=output, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=Path.cwd(),
                        help="Restored Lake project, by default the current directory")
    parser.add_argument("--source-dir", type=Path, help="Directory of original external files for offline use")
    parser.add_argument("--output", type=Path, help="New directory for generated sources and Lean objects")
    parser.add_argument("--threads", type=int, default=3)
    parser.add_argument("--prepare-only", action="store_true", help="Only pin, verify and assemble source files")
    parser.add_argument("--replay", action="store_true", help="Run leanchecker on the generated modules too")
    args = parser.parse_args()
    if args.prepare_only and (args.output is None or args.replay):
        parser.error("--prepare-only requires --output and excludes --replay")
    if args.threads < 1:
        parser.error("Expected a positive thread count")
    if args.output is not None and (args.output.exists() or args.output.is_symlink()):
        parser.error("Use an output directory that does not already exist")
    units = dict(sources(args.project.resolve(strict=True), args.source_dir))
    with tempfile.TemporaryDirectory(prefix="area-proof-") as temp:
        output = args.output.resolve() if args.output else Path(temp).resolve() / "lean"
        prepare(output, units)
        print(f"Prepared pinned sources in {output}", flush=True)
        if not args.prepare_only:
            compile_and_check(output, units, args.threads, args.replay)


if __name__ == "__main__":
    main()
