"""Rebuild the exact import-free inputs to the fixed-target goal checker."""

import argparse
import json
from pathlib import Path

from replay import HERE, ROOT, render, verified

GOAL = "goal:14efe3a8cbce1c0a551c3baddddb7e2b7f505a39aa39654530f18c3e2a13ada9"
THEOREM = "MandelbrotArea.Periods.Parapuzzle.Gluing.fixed_target"
OPTIONS = "set_option maxHeartbeats 4500000\nset_option maxRecDepth 6000\n"
RAY = ROOT / ".lake/packages/ray"
NOTICE = """/-
Adapted from Ray by Geoffrey Irving and contributors, https://github.com/girving/ray at 75d38a904591d9ae222c5ee99952815ef07b60d9.
Modified for the ScienceJournal Lean context. Imports replaced by the supplied module environment. File scopes made explicit. The Ray partial-supremum lemma has a distinct name.
"""


def source_lines(text):
    """Use file-mode declarations in place of module export modifiers."""
    for line in text.splitlines(keepends=True):
        if line.startswith("@[expose] "):
            line = line.removeprefix("@[expose] ")
        elif line.startswith("@[expose, "):
            line = "@[" + line.removeprefix("@[expose, ")
        yield line


def block(name, pieces, adapters):
    """Copy declaration ranges and preserve the original module scopes."""
    if name in adapters:
        source = adapters[name]
    else:
        root = RAY if name.startswith("Ray.") else ROOT
        parts = name.split(".")
        if parts[0] not in {"Ray", "MandelbrotArea"} or not all(p.isidentifier() for p in parts):
            raise ValueError(f"Invalid module: {name}")
        source = root.joinpath(*parts).with_suffix(".lean").read_text(encoding="utf-8")
    lines = list(source_lines(source))
    out = [f"\n/- Source module {name} -/\nsection\n"]
    for item in pieces:
        if isinstance(item, str):
            out.append(item)  # section closures and full-Mathlib adjustments
        elif isinstance(item, int):
            out.append("\n" * item)
        else:
            start, stop = item
            if not 1 <= start <= stop <= len(lines):
                raise ValueError(f"Invalid range in {name}: {item}")
            out.extend(lines[start - 1:stop])
    return "".join(out)


def assemble(folder):
    adapters = render(folder)
    plan = json.loads((HERE / "assembly.json").read_text(encoding="utf-8"))
    notice = NOTICE + (RAY / "LICENSE").read_text(encoding="utf-8") + "\n-/\n"
    result = {}
    for name, record in plan.items():
        if not name.isidentifier():
            raise ValueError(f"Invalid output name: {name}")
        if name.startswith("MRMT"):
            # These exact files stay with their original public author.
            text = adapters["Orbit" + name[-1]].split("\n", 1)[1]
        else:
            header = notice if name.startswith("RayPack") else ""
            text = header + OPTIONS + "".join(
                block(module, ranges, adapters) for module, ranges in record["slices"]
            )
        data = text.encode("utf-8")
        if len(data) > 1_000_000:
            raise ValueError(f"Checker size exceeded in {name}")
        verified(data, record["sha256"], name)
        result[name] = data
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new directory for the import-free sources")
    parser.add_argument("--source-dir", type=Path, help="read pinned MRMT files offline")
    args = parser.parse_args()
    contents = assemble(args.source_dir)
    args.output.mkdir(mode=0o700)
    for name, data in contents.items():
        (args.output / f"{name}.lean").write_bytes(data)
    uses = " ".join(f"--uses {name}.lean" for name in contents if name != "CheckFixed")
    print(f"Verified all inputs. From {args.output} run")
    print(f"node sj-harness.mjs goal-check {GOAL} CheckFixed.lean "
          f"--theorem {THEOREM} --minutes 50 {uses}")


if __name__ == "__main__":
    main()
