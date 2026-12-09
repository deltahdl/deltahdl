"""Build and run deltahdl locally from a clean checkout of a commit, with stage copies laid over it.

python3 .claude/scripts/local_build.py sync [--rev REV] [--file REPO_PATH=FILE ...] [--stage DIR]
python3 .claude/scripts/local_build.py build TARGET ...
python3 .claude/scripts/local_build.py test TARGET [--filter GTEST_PATTERN]
python3 .claude/scripts/local_build.py run [ARG ...]

sync    points the worktree build-local/tree at REV (HEAD by default), discards every
        change in it, then copies each FILE over REPO_PATH. --stage DIR copies every file
        of DIR over the tracked path that has the same base name, and fails when a base
        name matches no tracked file or more than one.
build   configures build-local/out (Debug, as CI's unit builds, with the clang++ of
        Homebrew's llvm@N, N being the major the synced commit's
        .github/actions/install-llvm defaults to, so that it compiles with CI's
        release; later runs regenerate it so a synced CMakeLists.txt takes effect,
        and configure it afresh when that compiler changes) and builds the named
        CMake targets, such as deltahdl or test_simulator_subclause_07_04_04d.
test    builds one unit or integration test target and runs its binary, passing
        --gtest_filter when a pattern is given.
run     builds the deltahdl binary and runs it with the arguments given.

The main working tree is never built: it may hold changes that are not HEAD.
Set DELTAHDL_LOCAL_CXX and DELTAHDL_LOCAL_CC to use another compiler, and
DELTAHDL_LOCAL_SANITIZERS=ON to build with ASan and UBSan as CI's test shards do.
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
ROOT = REPO / "build-local"
TREE = ROOT / "tree"
OUT = ROOT / "out"
LLVM_ACTION = Path(".github/actions/install-llvm/action.yml")
LLVM_MAJOR = re.compile(r"^  major:\n    default: '(\d+)'$", re.M)
SANITIZERS = os.environ.get("DELTAHDL_LOCAL_SANITIZERS", "OFF")
JOBS = str(os.cpu_count() or 4)


def run(cmd, cwd=None):
    print("+ " + " ".join(str(part) for part in cmd), flush=True)
    result = subprocess.run([str(part) for part in cmd], cwd=cwd)
    if result.returncode != 0:
        sys.exit(f"command failed with exit code {result.returncode}: {' '.join(str(p) for p in cmd)}")


def git(*args, cwd=REPO):
    return subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True, text=True).stdout


def tracked_by_name(rev):
    names = {}
    for path in git("ls-tree", "-r", "--name-only", rev).splitlines():
        names.setdefault(Path(path).name, []).append(path)
    return names


def overlays(args, rev):
    pairs = []
    for item in args.file or []:
        if "=" not in item:
            sys.exit(f"--file takes REPO_PATH=FILE, not {item!r}")
        dest, src = item.split("=", 1)
        pairs.append((dest, Path(src)))
    for stage in args.stage or []:
        names = tracked_by_name(rev)
        for src in sorted(Path(stage).iterdir()):
            if not src.is_file():
                continue
            matches = names.get(src.name, [])
            if len(matches) != 1:
                sys.exit(f"{src} matches {len(matches)} tracked files ({', '.join(matches) or 'none'}); "
                         "give it with --file REPO_PATH=FILE instead")
            pairs.append((matches[0], src))
    return pairs


def sync(args):
    rev = git("rev-parse", args.rev).strip()
    if not (TREE / ".git").exists():
        ROOT.mkdir(parents=True, exist_ok=True)
        run(["git", "worktree", "add", "--detach", TREE, rev], cwd=REPO)
    else:
        run(["git", "checkout", "--detach", "--force", rev], cwd=TREE)
        run(["git", "clean", "-fd"], cwd=TREE)
    laid = overlays(args, rev)
    for dest, src in laid:
        if not src.is_file():
            sys.exit(f"no such file: {src}")
        target = TREE / dest
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, target)
        print(f"laid {src} over {dest}", flush=True)
    print(f"build-local/tree is {rev} with {len(laid)} file(s) laid over it", flush=True)


def compilers():
    if "DELTAHDL_LOCAL_CXX" in os.environ and "DELTAHDL_LOCAL_CC" in os.environ:
        return os.environ["DELTAHDL_LOCAL_CXX"], os.environ["DELTAHDL_LOCAL_CC"]
    found = LLVM_MAJOR.search((TREE / LLVM_ACTION).read_text())
    if not found:
        sys.exit(f"found no default major in {LLVM_ACTION} at build-local/tree")
    major = found.group(1)
    bin_dir = Path(f"/opt/homebrew/opt/llvm@{major}/bin")
    cxx = os.environ.get("DELTAHDL_LOCAL_CXX", str(bin_dir / "clang++"))
    cc = os.environ.get("DELTAHDL_LOCAL_CC", str(bin_dir / "clang"))
    for compiler in (cxx, cc):
        if not os.access(compiler, os.X_OK):
            sys.exit(f"{compiler} is missing: CI builds this commit with LLVM {major}, so run "
                     f"'brew install llvm@{major}', or set DELTAHDL_LOCAL_CXX and DELTAHDL_LOCAL_CC")
    return cxx, cc


def cached_compiler():
    for line in (OUT / "CMakeCache.txt").read_text().splitlines():
        if line.startswith("CMAKE_CXX_COMPILER:"):
            return line.split("=", 1)[1]
    return None


def configure():
    if not (TREE / ".git").exists():
        sys.exit("build-local/tree does not exist yet: run sync first")
    cxx, cc = compilers()
    if (OUT / "CMakeCache.txt").exists():
        cached = cached_compiler()
        if cached == cxx:
            run(["cmake", "-S", TREE, "-B", OUT])
            return
        print(f"build-local/out was configured with {cached}; configuring it afresh with {cxx}", flush=True)
        shutil.rmtree(OUT)
    generator = ["-G", "Ninja"] if shutil.which("ninja") else []
    run(["cmake", "-S", TREE, "-B", OUT, *generator,
         f"-DCMAKE_CXX_COMPILER={cxx}", f"-DCMAKE_C_COMPILER={cc}",
         "-DCMAKE_BUILD_TYPE=Debug",
         "-DCMAKE_CXX_FLAGS_DEBUG=-gline-tables-only",
         "-DCMAKE_C_FLAGS_DEBUG=-gline-tables-only",
         f"-DDELTAHDL_SANITIZERS={SANITIZERS}"])


def build(targets):
    configure()
    run(["cmake", "--build", OUT, "--parallel", JOBS, "--target", *targets])


def binary(target):
    found = [p for p in OUT.rglob(target) if p.is_file() and os.access(p, os.X_OK)]
    if len(found) != 1:
        sys.exit(f"found {len(found)} binaries named {target} under build-local/out")
    return found[0]


def test(args):
    build([args.target])
    cmd = [binary(args.target)]
    if args.filter:
        cmd.append(f"--gtest_filter={args.filter}")
    run(cmd, cwd=binary(args.target).parent)


def deltahdl(args):
    build(["deltahdl"])
    run([binary("deltahdl"), *args.args])


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest="command", required=True)
    p_sync = sub.add_parser("sync")
    p_sync.add_argument("--rev", default="HEAD")
    p_sync.add_argument("--file", action="append")
    p_sync.add_argument("--stage", action="append")
    p_build = sub.add_parser("build")
    p_build.add_argument("targets", nargs="+")
    p_test = sub.add_parser("test")
    p_test.add_argument("target")
    p_test.add_argument("--filter")
    p_run = sub.add_parser("run")
    p_run.add_argument("args", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if args.command == "sync":
        sync(args)
    elif args.command == "build":
        build(args.targets)
    elif args.command == "test":
        test(args)
    else:
        deltahdl(args)


if __name__ == "__main__":
    main()
