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

# Additional proposals validated with the bounded integer checker.
# Rejected entries are rechecked using the multi-precision path.
EXTRA = [
    ("beyond", "1e-16", "1e-15", "512", "8192"),
    ("minor", "1e-16", "2e-14", "1", "512"),
    ("deep", "1e-17", "1e-16", "512", "12000"),
    ("grid", "6", "320", "1e-14", "14"),
]


def linecount(path):
    with path.open("rb") as f:
        return sum(1 for _ in f)


def extra(args, full):
    out = args.output
    short = []
    atoms = out / "atoms.txt"
    for tag, *opts in EXTRA:
        sat = out / f"{tag}.sat"
        tool = "grid" if tag == "grid" else "satellites"
        run([args.tools / tool, *opts], atoms, sat)
        good = out / f"{tag}.out"
        retry = out / f"{tag}.seed"
        with sat.open("rb") as f, good.open("xb") as g, retry.open("xb") as h:
            subprocess.run(
                [args.tools / "fast"], stdin=f, stdout=g, stderr=h, check=True
            )
        nr = linecount(retry)
        ng = linecount(good)
        if not ng or ng + nr != linecount(sat):
            raise RuntimeError(f"wrong row count for {sat}")
        short.append(good)
        if nr:
            unfiltered = out / f"{tag}.retry"
            run([args.tools / "check", "--linear"], retry, unfiltered)
            if nr != linecount(unfiltered):
                raise RuntimeError(f"retry failed for {sat}")
            full.append(unfiltered)
        print(tag, ng, "short checks and", nr, "full retries", flush=True)
        if tag == args.through:
            break
    combined = out / "periods.txt"
    with combined.open("xb") as f:
        subprocess.run(
            [args.tools / "merge", *full, "--short", *short], stdout=f, check=True
        )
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
        "--through", choices=["base"] + [x[0] for x in BATCHES + EXTRA], default="add"
    )
    ap.add_argument(
        "--prepare-only",
        action="store_true",
        help="generate only full-precision seeds without verification",
    )
    args = ap.parse_args()
    args.tools = args.tools.resolve()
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
    if args.through in {x[0] for x in EXTRA}:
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
