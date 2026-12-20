"""Offline replay for a pinned list of Newton seeds from ScienceJournal."""

import argparse
import gzip
import hashlib
import math
import shutil
import subprocess
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from pathlib import Path

from accumulate import Aggregate, dec

DIGEST = "a32b291753008ff9ce7b52115422eaeb013465c1d52075a7030f369a601e170e"
# tag, min cost, max cost, strict lower period cutoff, upper period cutoff,
# number of deterministic shards, Taylor order for each row.
BATCHES = [
    ("add", "1e-14", "1", 512, 4096, 2, 1),
    ("next", "1e-15", "1e-14", 512, 8192, 5, 1),
    ("fill", "2e-14", "1", 1, 512, 1, 2),
]

# Each proposal stage names its inputs. Only the original data has
# to be downloaded. Every subsequent seed is generated locally.
# A mesh sweep may be split into fixed horizontal residue classes.
# Including all classes preserves the order of the reference merge.
EXTRA = [
    ("beyond", "satellites", ("atoms",), ("1e-16", "1e-15", "512", "8192")),
    ("minor", "satellites", ("atoms",), ("1e-16", "2e-14", "1", "512")),
    ("deep", "satellites", ("atoms",), ("1e-17", "1e-16", "512", "12000")),
    ("grid", "grid", ("atoms",), ("6", "320", "1e-14", "14")),
    ("buds", "satellites", ("grid",), ("1e-17", "1", "1", "4096")),
    ("polish", "refine", ("grid",), (1e-13, 3, False)),
    ("mesh", "sweep", ("atoms", "grid"), ("8", "512", "2e-14", "14")),
    ("low", "satellites", ("atoms",), ("1e-18", "1e-16", "1", "512")),
    ("smallbuds", "satellites", ("grid",), ("1e-18", "1e-17", "1", "4096")),
    ("branches", "satellites", ("mesh",), ("1e-18", "1", "1", "4096")),
    ("full", "refine", ("mesh",), (4e-13, 2, True)),
    (
        "later",
        "offspring",
        ("minor", "buds", "low", "branches", "smallbuds"),
        ("1e-18", "1", "1", "24000"),
    ),
    (
        "upper",
        "offspring",
        ("add", "next", "beyond", "deep"),
        ("1e-17", "1", "1", "24000"),
    ),
    ("thin", "satellites", ("atoms",), ("1e-18", "1e-17", "512", "18000")),
    ("tier", "offspring", ("upper", "later"), ("1e-17", "1", "1", "24000")),
    ("gridjet", "quadratic", ("grid", "mesh"), (0.0,)),
    (
        "satjet",
        "quadratic",
        ("add", "next", "minor", "buds", "branches", "smallbuds"),
        (1e-17,),
    ),
    ("wide", "grid2", ("atoms", "grid", "mesh"), ("9", "700", "2e-15", "14")),
    ("sprouts", "offspring", ("wide",), ("1e-18", "1", "1", "24000")),
    ("third", "offspring", ("upper", "later"), ("1e-18", "1e-17", "1", "24000")),
    (
        "finer",
        "offspring",
        ("add", "next", "beyond", "deep"),
        ("1e-18", "1e-17", "1", "24000"),
    ),
    ("refined", "refine", ("wide",), (1e-12, 2, True)),
    ("ultra", "satellites", ("atoms",), ("1e-19", "1e-18", "512", "32000")),
    ("nano", "grid4", ("atoms", "grid", "mesh", "wide"), ("10", "882", "3e-16", "14")),
    ("nanosat", "offspring", ("nano",), ("1e-18", "1", "1", "32000")),
    ("nanofull", "refine", ("nano",), (1e-12, 3, True)),
    (
        "descendants",
        "offspring",
        ("upper", "later", "tier", "finer", "third"),
        ("1e-19", "1e-18", "1", "32000"),
    ),
    (
        "grandchildren",
        "offspring",
        ("tier", "finer", "third", "sprouts", "nanosat"),
        ("1e-18", "1", "1", "32000"),
    ),
    (
        "ancestry",
        "offspring",
        ("add", "next", "beyond", "deep", "thin"),
        ("1e-19", "1e-18", "1", "32000"),
    ),
    (
        "meshbuds",
        "offspring",
        ("wide", "nano"),
        ("1e-19", "1e-18", "1", "32000"),
    ),
    ("ribs", "satellites", ("grid", "mesh"), ("1e-19", "1e-18", "1", "32000")),
    ("inner", "satellites", ("atoms",), ("1e-19", "1e-18", "1", "512")),
    (
        "affiliates",
        "offspring",
        ("minor", "low", "buds", "branches", "smallbuds", "sprouts", "nanosat"),
        ("1e-19", "1e-18", "1", "32000"),
    ),
    (
        "pico",
        "grid4",
        ("atoms", "grid", "mesh", "wide", "nano"),
        ("11", "1280", "8e-17", "14"),
    ),
    ("halo", "satellites", ("atoms",), ("5e-20", "1e-19", "512", "48000")),
    ("spray", "offspring", ("pico",), ("1e-19", "1", "1", "32000")),
    ("picofull", "refine", ("pico",), (1e-12, 3, True)),
]


def linecount(path):
    with path.open("rb") as f:
        return sum(1 for _ in f)


def feed(argv, inputs, dest):
    with subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=dest) as process:
        with process.stdin as pipe:
            for path in inputs:
                with path.open("rb") as data:
                    shutil.copyfileobj(data, pipe)
        if process.wait():
            raise RuntimeError(f"proposal command failed: {argv}")


def grid_atoms(args, tag):
    out = args.output
    if tag == "atoms":
        return out / "atoms.txt"
    atoms = out / f"{tag}.atoms"
    if not atoms.exists():
        seeds = out / f"{tag}.centers"
        with (out / f"{tag}.sat").open() as f, seeds.open("x") as g:
            print("# new seeds", file=g)
            for row in f:
                print(*row.split()[:3], file=g)
        run([args.tools / "jets"], seeds, atoms)
    return atoms


def proposed(args, tag, tool, sources, opts):
    out = args.output
    sat = out / f"{tag}.sat"
    if tool == "offspring":
        inputs = [out / f"{name}.sat" for name in sources]
        with sat.open("xb") as f:
            feed([args.tools / "satellites", *opts, "--offspring"], inputs, f)
    else:
        inputs = [
            out / f"{s}.sat" if s in ("wide", "nano") else grid_atoms(args, s)
            for s in sources
        ]
        with sat.open("xb") as f:
            if tool in ("sweep", "grid2", "grid4"):
                parts = 4 if tool == "grid4" else 2
                for j in range(parts):
                    feed([args.tools / "grid", *opts, str(j), str(parts)], inputs, f)
            else:
                feed([args.tools / tool, *opts], inputs, f)
    return sat


def refine(source, out, tag, cutoff, shards, compact):
    paths = [out / f"{tag}{j}.seed" for j in range(shards)]
    with ExitStack() as stack, source.open() as data:
        files = [stack.enter_context(path.open("x")) for path in paths]
        count = 0
        for j, row in enumerate(data):
            p, x, y, v = row.split()
            a = float(v)
            if a < cutoff:
                continue
            order = 7 if a >= 1e-10 else 4 if a >= 1e-11 else 3 if a >= 1e-12 else 2
            print(p, x, y, order, file=files[(count if compact else j) % shards])
            count += 1
    return paths


def quadratic_inputs(out, sources, cutoff, dest):
    count = 0
    for s in sources:
        with (out / f"{s}.sat").open("rb") as data:
            for row in data:
                if cutoff:
                    p, _, _, a = row.split()
                    if float(a) < cutoff * int(p):
                        continue
                dest.write(row)
                count += 1
    if not count:
        raise ValueError("no quadratic proposals")
    return count


def extra(args, full):
    out = args.output
    short = []
    for tag, tool, sources, opts in EXTRA:
        if tool == "refine":
            paths = refine(out / f"{sources[0]}.sat", out, tag, *opts)
            with ThreadPoolExecutor(max_workers=args.workers) as pool:
                jobs = [
                    pool.submit(check, args.tools / "check", path, False)
                    for path in paths
                ]
                full.extend(job.result() for job in jobs)
            if tag == args.through:
                break
            continue
        good = out / f"{tag}.out"
        retry = out / f"{tag}.seed"
        quad = tool in ("quadratic", "grid2", "grid4")
        if tool != "quadratic":
            proposed(args, tag, tool, sources, opts)
        with good.open("xb") as g, retry.open("xb") as h:
            if tool == "quadratic":
                with subprocess.Popen(
                    [args.tools / "quadratic"],
                    stdin=subprocess.PIPE,
                    stdout=g,
                    stderr=h,
                ) as proc:
                    with proc.stdin as dest:
                        expected = quadratic_inputs(out, sources, *opts, dest)
                    if proc.wait():
                        raise RuntimeError("quadratic check failed")
            else:
                sat = out / f"{tag}.sat"
                expected = linecount(sat)
                with sat.open("rb") as f:
                    subprocess.run(
                        [args.tools / ("quadratic" if quad else "fast")],
                        stdin=f,
                        stdout=g,
                        stderr=h,
                        check=True,
                    )
        nr = linecount(retry)
        ng = linecount(good)
        if not ng or ng + nr != expected:
            raise RuntimeError(f"wrong row count for {tag}")
        short.append(good)
        if nr:
            unfiltered = out / f"{tag}.retry"
            run(
                [args.tools / "check"] if quad else [args.tools / "check", "--linear"],
                retry,
                unfiltered,
            )
            if nr != linecount(unfiltered):
                raise RuntimeError(f"retry failed for {tag}")
            full.append(unfiltered)
        print(tag, ng, "short checks and", nr, "full retries", flush=True)
        if tag == args.through:
            break
    combined = out / "periods.txt"
    merged = out / "before_inventory.txt" if args.through == "inventory" else combined
    options = ["--tight"] if args.tight else []
    options.extend(["--batches", str(args.batches)])
    with merged.open("xb") as f:
        subprocess.run(
            [args.tools / "merge", *options, *full, "--short", *short],
            stdout=f,
            check=True,
        )
    if args.through == "inventory":
        from inventory import evaluate, replace_periods

        table = evaluate(out / "inventory", args.tools, 24)
        replace_periods(merged, table, combined)
    name, reps, count, dropped, t = combined.read_text().splitlines()[-1].split()
    if name != "total" or int(t) <= 0:
        raise ValueError("incomplete summary")
    print("Distinct representatives", reps)
    print("Distinct components", count)
    print("Discarded representatives", dropped)
    print("Area is greater than", dec(int(t)))
    print("Integer numerator in units of pi / 2^120", t)


def terms(fields):
    p = int(fields[0])
    a, b, c = map(float, fields[3:6])
    if p <= 16:
        return 21
    if p <= 36:
        return 12
    if a - c > 2e-17 and a > b:
        f = max(0.004, min(0.35, 4 * (a - c) / (a - b)))
        return min(13, 3 + max(0, math.ceil(math.log(2e-17 / (a - c)) / math.log(f))))
    return 2 if a - b > 2e-17 else 1


def run(argv, src, dst):
    with src.open("rb") as f, dst.open("xb") as g:
        subprocess.run(argv, stdin=f, stdout=g, check=True)


def thin(source, atoms, output):
    # A speed optimization for discovery. Final deduplication uses integers.
    import numpy as np
    from scipy.spatial import cKDTree

    a = np.loadtxt(source)
    b = np.loadtxt(atoms, usecols=(0, 1, 2))
    dist = cKDTree(b).query(a[:, :3], p=np.inf)[0]
    with output.open("x") as dest:
        np.savetxt(dest, a[dist > 1e-11], fmt=["%d", "%.17g", "%.17g", "%.16g"])


def split(source, out, tag, shards, k):
    paths = [out / f"{tag}{j}.seed" for j in range(shards)]
    with ExitStack() as stack, source.open() as data:
        files = [stack.enter_context(path.open("x")) for path in paths]
        for j, line in enumerate(data, start=int(tag != "base")):
            fields = line.split()
            print(*fields[:3], k or terms(fields), file=files[j % shards])
    return paths


def check(tool, src, linear):
    dst = src.with_suffix(".out")
    run([tool, "--linear"] if linear else [tool], src, dst)
    with src.open() as a, dst.open() as b:
        n = sum(1 for _ in b)
        if not n or n != sum(1 for _ in a):
            raise RuntimeError(f"wrong row count for {src}")
    print(dst.name, n, "checked", flush=True)
    return dst


def prepare(args):
    src = args.source
    if hashlib.sha256(src.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("expected the compressed study data/components.txt.gz")
    out = args.output
    out.mkdir(parents=True, exist_ok=False)
    centers = out / "centers.txt"
    with gzip.open(src, "rb") as source, centers.open("xb") as target:
        shutil.copyfileobj(source, target)
    atoms = out / "atoms.txt"
    run([args.tools / "jets"], centers, atoms)
    with atoms.open() as data:
        if sum(1 for _ in data) != 617591:
            raise ValueError("incomplete initial proposal list")
    jobs = [(path, False) for path in split(atoms, out, "base", 6, None)]
    for tag, lo, hi, p, q, shards, k in BATCHES:
        if args.through == "base":
            break
        batch = out / f"{tag}.sat"
        run([args.tools / "satellites", lo, hi, str(p), str(q)], atoms, batch)
        if tag == "fill":
            thin(batch, atoms, out / "missing.txt")
            batch = out / "missing.txt"
        jobs.extend((path, True) for path in split(batch, out, tag, shards, k))
        if args.through == tag:
            break
    return jobs


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source", type=Path, help="original components.txt.gz")
    ap.add_argument("output", type=Path, help="a new directory for results")
    ap.add_argument(
        "--tools",
        type=Path,
        default=Path.cwd(),
        help="folder with the compiled programs",
    )
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument(
        "--tight", action="store_true", help="merge with individual disk bounds"
    )
    ap.add_argument(
        "--batches", type=int, default=1, help="number of merge passes (1 to 128)"
    )
    ap.add_argument(
        "--through",
        choices=["base", "inventory"] + [x[0] for x in BATCHES + EXTRA],
        default="add",
    )
    ap.add_argument(
        "--prepare-only",
        action="store_true",
        help="generate only full-precision seeds without verification",
    )
    args = ap.parse_args()
    args.tools = args.tools.resolve()
    if not 1 <= args.batches <= 128:
        ap.error("batches must be between 1 and 128")
    if args.workers < 1:
        ap.error("workers must be positive")
    jobs = prepare(args)
    if args.prepare_only:
        print("Proposals only. No area bound has been checked.")
        return
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        tasks = [
            pool.submit(check, args.tools / "check", path, linear)
            for path, linear in jobs
        ]
        outputs = [task.result() for task in tasks]
    if args.through == "inventory" or args.through in {x[0] for x in EXTRA}:
        extra(args, outputs)
        return
    total = Aggregate()
    for path in outputs:
        total.read(path)
        print(path.name, total.count, total.t, dec(total.t), flush=True)
    print("Distinct components", total.count)
    print("Discarded representatives", total.duplicates)
    print("Area is greater than", dec(total.t))
    print("Integer numerator in units of pi / 2^120", total.t)


if __name__ == "__main__":
    main()
