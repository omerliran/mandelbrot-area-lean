"""Check a finite inventory of attracting centers, independently of meshes.

Only the verified Q192 records from check --inventory are used for
area and count. Each expected cardinality is an upper bound from the
degree of the critical polynomial after accounting for earlier periods.
"""

import argparse
import math
import subprocess
from pathlib import Path

from accumulate import Aggregate, dec


def order(a):
    # Estimate for allocation only. Every coefficient is rechecked.
    if a >= 1e-8:
        return 48
    if a >= 1e-11:
        return 24
    if a >= 1e-13:
        return 12
    if a >= 1e-16:
        return 5
    return 2


def seeds(source, target, stop):
    with source.open() as f, target.open("x") as g:
        print(1, 0, 0, 2, file=g)
        for line in f:
            p, x, y, a = line.split()
            if not (2 <= int(p) <= stop and math.isfinite(float(a))):
                raise ValueError("invalid proposal")
            print(p, x, y, order(float(a)), file=g)


def records(path):
    with path.open() as f:
        for line in f:
            tag, *fields = line.split()
            if tag != "Q192" or len(fields) != 6:
                raise ValueError("expected a Q192 inventory record")
            yield tuple(map(int, fields))


def verify(path, stop):
    from itertools import groupby

    # A fresh fine-grid disjointness check for each exact period.
    sizes = {}
    totals = {}
    for p, group in groupby(records(path), key=lambda row: row[0]):
        if p != len(sizes) + 1 or p > stop:
            raise ValueError("period missing or out of order")
        data = Aggregate()
        for row in group:
            data.add(*row)
        size = (1 << (p - 1)) - sum(n for q, n in sizes.items() if p % q == 0)
        if data.count != size:
            raise ValueError(f"period {p}: found {data.count}, expected {size}")
        sizes[p] = size
        # Round down once per period to the main area grid.
        totals[p] = data.tiles, data.count, data.duplicates, data.t >> 72
        print("inventory", p, *totals[p], flush=True)
    if len(sizes) != stop:
        raise ValueError("incomplete inventory")
    return totals


def run(argv, src, dest):
    with src.open("rb") as f, dest.open("xb") as g:
        subprocess.run(argv, stdin=f, stdout=g, check=True)


def replace_periods(original, table, result):
    """Keep one full lower bound per period, with no addition across lists."""
    from bands import read_summary

    read_summary(original)
    rows = {}
    for line in original.read_text().splitlines():
        label, *data = line.split()
        if label != "total":
            rows[int(label)] = tuple(map(int, data))
    for p, full in table.items():
        old = rows.get(p, (0, 0, 0, 0))
        if old[1] > full[1]:
            raise ValueError("old count exceeds the exact count")
        # Use the complete set for the count. Either area bound holds
        # for this entire set. The dropped count includes the old rows.
        rows[p] = (
            full[0],
            full[1],
            full[2] + old[0] + old[2],
            max(full[3], old[3]),
        )
    with result.open("x") as f:
        for p, row in sorted(rows.items()):
            print(p, *row, file=f)
        print("total", *(sum(col) for col in zip(*rows.values())), file=f)
    read_summary(result)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output", type=Path)
    ap.add_argument("--tools", type=Path, default=Path.cwd())
    ap.add_argument("--through", type=int, choices=range(2, 25), default=24)
    args = ap.parse_args()
    table = evaluate(args.output, args.tools.resolve(), args.through)
    print("Certified centers", sum(r[1] for r in table.values()))
    print("Attracting area greater than", dec(sum(r[3] for r in table.values())))


def evaluate(out, tools, stop):
    out.mkdir(parents=True, exist_ok=False)
    source = out / "levels.sat"
    with source.open("xb") as f:
        subprocess.run(
            [tools / "levels", "2", str(stop), "16", "4"],
            stdout=f,
            check=True,
        )
    seed = out / "inventory.seed"
    result = out / "inventory.out"
    seeds(source, seed, stop)
    run([tools / "check", "--inventory"], seed, result)
    return verify(result, stop)


if __name__ == "__main__":
    main()
