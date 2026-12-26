#!/usr/bin/env python3
"""Reconstruct the separate Lean 4.35 source tree from verified inputs."""

import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import string
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
URLS = {
    "kurik": "https://github.com/KaarelKurik/mandelbrot-mlc.git",
    "tauceti": "https://github.com/TauCetiProject/TauCeti.git",
}
PROJECT = ("lakefile.toml", "lake-manifest.json", "lean-toolchain",
           "LICENSE-Kurik", "LICENSE-TauCeti", "LICENSE-Mathlib")
PORTED = ("ported/LICENSE-Carleson", "ported/LICENSE-NoWanderingDomains",
          "ported/README.md", "ported/CHANGES.md")
AREA_META = ("SingleFold/LICENSE", "SingleFold/SOURCE.md")
ASSETS = ("restore.py", "NOTICE.md", "MandelbrotArea.txt", "TauCeti.txt",
          "kurik.patch", "tauceti.patch", *PORTED)
CHARS = frozenset(string.ascii_letters + string.digits + "_.-")
RESERVED = {"con", "prn", "aux", "nul"} | {
    p + str(i) for p in ("com", "lpt") for i in range(1, 10)
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def safe(name):
    for part in name.split("/"):
        require(part and set(part) <= CHARS and part[0] not in ".-" and
                part[-1] != "." and part.lower().split(".")[0] not in RESERVED,
                f"unsafe relative path {name!r}")
    return name


def digest(data):
    return hashlib.sha256(data).hexdigest()


def tree(files):
    """Hash the ordered UTF-8 sha256sum lines, including each final newline."""
    lines = "".join(f"{digest(files[p])}  {safe(p)}\n" for p in sorted(files))
    return {"files": len(files), "sha256": digest(lines.encode("utf-8"))}


def verify(label, expected, files):
    actual = tree(files)
    require(expected == actual, f"{label} mismatch. Expected {expected}, got {actual}")


def read_files(root, names):
    files = {}
    dirs = set()
    for name in names:
        file = root
        for part in safe(name).split("/")[:-1]:
            file = file / part
            if file not in dirs:
                require(not file.is_symlink() and file.is_dir(), f"unsafe or missing {file}")
                dirs.add(file)
        file = root / name
        require(not file.is_symlink() and file.is_file(), f"unsafe or missing {file}")
        files[name] = file.read_bytes()
    return files


def inventory(assets, directory):
    names = assets[directory + ".txt"].decode("ascii").splitlines()
    require(names and sorted(set(names)) == names, f"bad inventory for {directory}")
    for name in names:
        require(name.endswith(".lean") or (directory == "MandelbrotArea" and name in AREA_META),
                f"unexpected {directory} entry {name!r}")
    return [directory + "/" + safe(n) for n in names]


def git(repo, *args, data=None, fetch=False):
    # A local read must not silently fetch missing objects from a partial clone.
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
               GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0", GIT_TERMINAL_PROMPT="0",
               GIT_ALLOW_PROTOCOL="https" if fetch else "")
    cmd = ["git", "--no-replace-objects", "-C", str(repo),
           "-c", "core.hooksPath=" + os.devnull, *args]
    return subprocess.run(cmd, check=True, input=data, stdout=subprocess.PIPE, env=env).stdout


def fetch_repo(parent, name, rev):
    repo = parent / name
    repo.mkdir()
    git(repo, "init", "--quiet", "--bare", "--template=")
    git(repo, "fetch", "--no-tags", "--no-recurse-submodules", "--depth=1",
        URLS[name], rev, fetch=True)
    return repo


def upstream(repo, name, rev, tau):
    """Read pinned tree objects directly, without checking out or running filters."""
    require(git(repo, "rev-parse", "--verify", rev + "^{commit}").strip() == rev.encode(),
            f"{name} revision is not a commit")
    listing = git(repo, "ls-tree", "-r", "-z", "--full-tree", rev)
    entries = {}
    for record in listing.rstrip(b"\0").split(b"\0"):
        info, path = record.split(b"\t", 1)
        entries[path.decode("utf-8", "surrogateescape")] = info.split()
    if name == "kurik":
        names = {p[5:]: p for p in entries if p in ("lean/MLC.lean", "lean/Solution.lean")
                 or p.startswith(("lean/MLC/", "lean/ported/"))}
        names["LICENSE-Kurik"] = "LICENSE"
    else:
        names = {p: p for p in tau}
        names["LICENSE-TauCeti"] = "LICENSE"
    objects = {}
    for out, src in sorted(names.items()):
        require(src in entries, f"{name} missing {src!r} at {rev}")
        mode, kind, oid = entries[src]
        require(mode == b"100644" and kind == b"blob", f"expected ordinary file {src!r}")
        objects[safe(out)] = oid
    query = b"".join(oid + b"\n" for oid in objects.values())
    stream = io.BytesIO(git(repo, "cat-file", "--batch", data=query))
    files = {}
    for path, oid in objects.items():
        found, kind, length = stream.readline().split()
        require(found == oid and kind == b"blob", f"unexpected object for {path}")
        files[path] = stream.read(int(length))
        require(stream.read(1) == b"\n", f"incomplete blob for {path}")
    require(not stream.read(), "trailing git output")
    return files


def span(field, sign):
    require(field.startswith(sign), "invalid hunk location")
    start, _, count = field[1:].partition(b",")
    n = int(count or b"1")
    require(n >= 0, "negative hunk length")
    return int(start) - int(n != 0), n


def patch(files, data):
    """Strict unified diff subset. Only replace bytes of existing in-memory files."""
    lines = io.BytesIO(data).readlines()
    lines.reverse()
    changed = set()
    while lines:
        header = lines.pop().split()
        require(len(header) == 4 and header[:2] == [b"diff", b"--git"], "bad diff header")
        a, b = header[2:]
        path = safe(a[2:].decode("ascii"))
        require(a.startswith(b"a/") and b == b"b/" + a[2:] and
                path.endswith(".lean") and path in files and path not in changed,
                f"unexpected patch target {path!r}")
        require(lines.pop() == b"--- " + a + b"\n" and lines.pop() == b"+++ " + b + b"\n",
                f"wrong paths for {path}")
        changed.add(path)
        old = io.BytesIO(files[path]).readlines()
        new, pos = [], 0
        require(lines and lines[-1].startswith(b"@@ "), f"no hunks for {path}")
        while lines and lines[-1].startswith(b"@@ "):
            left, minus, plus, right = lines.pop().split()
            require(left == right == b"@@", "bad hunk header")
            start, before = span(minus, b"-")
            dest, after = span(plus, b"+")
            require(pos <= start <= len(old) - before, f"bad source offset in {path}")
            new.extend(old[pos:start])
            pos = start
            require(dest == len(new), f"bad destination offset in {path}")
            while pos < start + before or len(new) < dest + after:
                line = lines.pop()
                op, body = line[:1], line[1:]
                require(op in (b" ", b"+", b"-") and body.endswith(b"\n"), "bad diff line")
                if op != b"+":
                    require(pos < start + before and old[pos] == body,
                            f"wrong context in {path} at line {pos + 1}")
                    pos += 1
                if op != b"-":
                    require(len(new) < dest + after, f"bad hunk size in {path}")
                    new.append(body)
        files[path] = b"".join(new + old[pos:])
    return len(changed)


def write_new(out, files):
    names = sorted(files)
    require(len({safe(p).lower() for p in names}) == len(names), "path collision")
    out.mkdir(mode=0o700)
    for name in names:
        path = out / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as file:
            file.write(files[name])


def check_output(out, expected):
    names = []
    require(out.is_dir() and not out.is_symlink(), f"unsafe or missing {out}")
    for f in out.iterdir():
        if f.name.startswith("."):
            continue
        require(not f.is_symlink(), f"unexpected symlink {f}")
        if f.is_dir():
            for p in f.rglob("*"):
                require(not p.is_symlink(), f"unexpected symlink {p}")
                if not p.is_dir():
                    names.append(p.relative_to(out).as_posix())
        else:
            names.append(f.name)
    verify("output", expected, read_files(out, names))


def restore(kit, lock, area, repos, temp):
    assets = read_files(kit, ASSETS)
    verify("kit assets", lock["assets"], assets)
    local = lock["project"]
    for p in local:
        require(p in PROJECT or p in ("Audit.lean", "KB.lean", "Compat.lean") or
                (p.startswith(("KB/", "Compat/")) and p.endswith(".lean")), f"bad project path {p!r}")
    files = read_files(kit, local)
    for p, data in files.items():
        require(digest(data) == local[p], f"project file mismatch for {p}")
    area_names = ["MandelbrotArea.lean", *inventory(assets, "MandelbrotArea")]
    base = read_files(area, area_names)
    verify("area sources", lock["area"], base)
    files.update(base)
    tau = inventory(assets, "TauCeti")
    for name, url in URLS.items():
        pin = lock["sources"][name]
        rev = pin["revision"]
        require(pin["url"] == url and len(rev) == 40 and set(rev) <= set("0123456789abcdef"),
                f"invalid pin for {name}")
        repo = repos[name] or fetch_repo(temp, name, rev)
        original = upstream(repo, name, rev, tau)
        verify(name, pin["input"], original)
        count = patch(original, assets[name + ".patch"])
        require(count == pin["changed"], f"unexpected edit count in {name}")
        verify(name + " after patches", pin["output"], original)
        for p in original.keys() & files.keys():
            require(original[p] == files[p], f"conflicting {p}")
        files.update(original)
    for p in PORTED:
        require(files[p] == assets[p], f"incorrect notice {p}")
    verify("restored tree", lock["output"], files)
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kurik", type=Path, help="Kurik clone or its lean subdirectory")
    parser.add_argument("--tauceti", type=Path, help="Tau Ceti clone")
    parser.add_argument("--fetch", action="store_true", help="fetch missing clones at the pinned commits")
    parser.add_argument("--area", type=Path, default=HERE.parent, help="root of the area repository")
    parser.add_argument("--output", type=Path, default=HERE / "work", help="fresh destination")
    parser.add_argument("--check", action="store_true", help="verify existing output only")
    args = parser.parse_args()
    lock = json.loads(read_files(HERE, ["port.lock.json"])["port.lock.json"])
    require(lock["format"] == 1, "unsupported lock format")
    out = args.output.absolute()
    if not args.check:
        require(not os.path.lexists(out), f"{out} already exists. Choose a fresh --output or use --check")
        repos = {k: getattr(args, k) for k in URLS}
        if not args.fetch and not all(repos.values()):
            parser.error("supply both --kurik and --tauceti for offline mode, or use --fetch")
        with tempfile.TemporaryDirectory(prefix=".port-", dir=out.parent) as scratch:
            files = restore(HERE, lock, args.area.resolve(strict=True), repos, Path(scratch))
            write_new(out, files)
            del files
    check_output(out, lock["output"])
    print(f"Verified {lock['output']['files']} files at {out}")
    print(f"Tree SHA-256 {lock['output']['sha256']}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, IndexError, TypeError, subprocess.CalledProcessError) as error:
        sys.exit(f"restore failed. {error}")
