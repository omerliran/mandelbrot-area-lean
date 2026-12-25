"""Replay the principal straightening proof against pinned public Lean sources."""

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FILESET = "fileset:62bc0f254f4ef4cc38181c922b6acb2c7e29e2863aafce8a3cb7b9da36acf66a"
DEPENDENCIES = {
    "MRMT1_BeurlingAndMorrey.lean": "3340bd2dd54f28b69269d0a01712d691112fb80bfcc10fd37b31a84548117c9a",
    "MRMT2_SmoothAndHomeo.lean": "6dd9603f51b0f090bf12d05012a75070090dad96b720eeb48e8edcb0ed9ab36d",
    "MRMT3_StraighteningAndMotion.lean": "ffe56ffcbc358717fba87fb6e3dfafc0a7262505edde993b797a9c6ec19e8da3",
}
MATHLIB = "e2059fbcffb53b6145739eeb971502678cabcd41619c4271fbce402df83c946d"


def verified(data, expected, name):
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"Digest mismatch for {name}")
    return data.decode("utf-8")


def source(name, folder):
    if folder is not None:
        data = (folder / name).read_bytes()
    else:
        url = f"https://sciencejournal.ai/api/v1/filesets/{FILESET}/file?path={name}"
        with urlopen(url, timeout=90) as stream:
            data = stream.read(2**20)
    return verified(data, DEPENDENCIES[name], name)


def render(folder):
    # Mathlib 4.35.0 and Ray both define ContinuousOn.partialSups.
    # Keep Ray's declaration. No other import or proof in Mathlib is edited.
    path = ROOT / ".lake/packages/mathlib/Mathlib.lean"
    lines = verified(path.read_bytes(), MATHLIB, path.name).splitlines()
    lines.remove("public import Mathlib.Topology.Order.PartialSups")
    units = {"Matched": "\n".join(lines) + "\n"}
    previous = "Matched"
    inputs = [source(name, folder) for name in DEPENDENCIES]
    for i, text in enumerate(inputs, start=1):
        module = f"Orbit{i}"
        units[module] = f"import {previous}\n" + text
        previous = module

    # Copy the original proof steps from the exact pinned source. The
    # ranges are one-based, inclusive. The omitted middle block only
    # gives two null-set consequences of the principal solution.
    proof = inputs[2].splitlines()
    sections = [(3817, 4163), (4179, 4192)]
    construction = "\n".join(
        line for start, end in sections for line in proof[start - 1 : end]
    )
    template = (HERE / "Retain.lean.in").read_text(encoding="utf-8")
    marker = "  -- INSERT THE VERIFIED GLUING CONSTRUCTION"
    if template.count(marker) != 1:
        raise ValueError("Expected a unique construction slot")
    units["Retain"] = template.replace(marker, construction)
    units["Connect"] = (HERE / "Connect.lean").read_text(encoding="utf-8")
    units["Deform"] = (HERE / "Deform.lean").read_text(encoding="utf-8")
    units["Regular"] = (HERE / "Regular.lean").read_text(encoding="utf-8")
    units["Round"] = (HERE / "Round.lean").read_text(encoding="utf-8")
    units["Solve"] = (HERE / "Solve.lean").read_text(encoding="utf-8")
    units["Fixed"] = (HERE / "Fixed.lean").read_text(encoding="utf-8")
    units["Spatial"] = (HERE / "Spatial.lean").read_text(encoding="utf-8")
    units["Fiber"] = (HERE / "Fiber.lean").read_text(encoding="utf-8")
    units["Rigid"] = (HERE / "Rigid.lean").read_text(encoding="utf-8")
    units["Compact"] = (HERE / "Compact.lean").read_text(encoding="utf-8")
    units["Attracting"] = (HERE / "Attracting.lean").read_text(encoding="utf-8")
    units["Straighten"] = (HERE / "Straighten.lean").read_text(encoding="utf-8")
    return units


def replay(work, units):
    env = os.environ.copy()
    if not env.get("LEAN_PATH"):
        raise RuntimeError("Run with lake env python3 swarm/straightening/replay.py")
    env["LEAN_PATH"] = str(work) + os.pathsep + env["LEAN_PATH"]
    options = ["-j4", "-DmaxHeartbeats=4500000", "-DmaxRecDepth=6000"]
    for module, text in units.items():
        path = work / f"{module}.lean"
        path.write_text(text, encoding="utf-8")
        print(f"Compiling {module}", flush=True)
        args = ["lean", *options, "-o", f"{module}.olean", path.name]
        subprocess.run(args, cwd=work, env=env, check=True)
    modules = [name for name in units if name != "Matched"]
    subprocess.run(["leanchecker", "-v", *modules], cwd=work, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, help="Read the three files offline")
    parser.add_argument("--keep", type=Path, help="Use a new directory and keep the generated Lean inputs")
    args = parser.parse_args()
    units = render(args.source_dir)
    if args.keep:
        work = args.keep.resolve()
        work.mkdir(mode=0o700)
        replay(work, units)
    else:
        with tempfile.TemporaryDirectory(prefix="principal-") as directory:
            replay(Path(directory).resolve(), units)


if __name__ == "__main__":
    main()
