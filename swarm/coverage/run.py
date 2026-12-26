"""Rebuild the two verified contact interfaces and export their dependencies."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(".lake/coverage-audit"),
                        help="New directory under the restored project")
    parser.add_argument("--threads", type=int, default=2)
    args = parser.parse_args()
    if args.threads < 1:
        parser.error("Expected at least one thread")
    env = os.environ.copy()
    if not env.get("LEAN_PATH") or not Path("KB/SwarmCoverage.lean").is_file():
        parser.error("Run under lake env from the restored KurikPort/work directory")
    if args.output.is_symlink() or args.output.exists():
        parser.error("Choose a new directory for --output")
    output = args.output.resolve()
    paths = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(output), *paths])
    binaries = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
    output.mkdir(mode=0o700)
    for name in ("CoverageSplit.lean", "Dependencies.lean"):
        shutil.copyfile(HERE / name, output / name)
    lean = [binaries / "lean", f"-j{args.threads}", "-DautoImplicit=false", "-DwarningAsError=true"]
    for command in (
        [*lean, "-o", "CoverageSplit.olean", "CoverageSplit.lean"],
        [binaries / "leanchecker", "-v", "CoverageSplit"],
        [*lean, "Dependencies.lean"],
    ):
        subprocess.run(command, cwd=output, env=env, check=True)
    print(f"Dependency manifest written to {output / 'proof-dependencies.jsonl'}")


if __name__ == "__main__":
    main()
