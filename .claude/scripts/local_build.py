import argparse
import os
import re
import shutil
import subprocess
import sys
from collections.abc import Iterable, Mapping, Sequence
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import NoReturn

USAGE = """Build and run deltahdl locally from a clean checkout of a commit, with stage copies \
laid over it.

python3 .claude/scripts/local_build.py sync [--rev REV] [--file REPO_PATH=FILE ...] [--stage DIR]
python3 .claude/scripts/local_build.py build TARGET ...
python3 .claude/scripts/local_build.py test TARGET ... [--filter GTEST_PATTERN]
python3 .claude/scripts/local_build.py run [ARG ...]

sync    points the worktree build-local/tree at REV (HEAD by default), discards every
        change in it, then copies each FILE over REPO_PATH. --stage DIR copies every file
        of DIR over the tracked path that has the same base name, and fails when DIR holds
        anything but files or a base name matches no tracked file or more than one.
build   configures build-local/out (Debug, as CI's unit builds, with clang++ and with
        Ninja, so that every target named builds in one parallel build; later
        runs regenerate it so a synced CMakeLists.txt takes effect, and
        configure it afresh when the compiler changes, when it was made with
        another generator or when it holds more than 50 GB, which empties it)
        and builds the named CMake targets, such as deltahdl or
        test_simulator_subclause_07_04_04d. It links with lld where that is
        installed: GNU ld runs out of memory when it links several test
        programs at once.
        googletest comes from its latest release, resolved with gh as CI's
        resolve-googletest does, unless DELTAHDL_GOOGLETEST_URL is set.
test    builds every unit or integration test target named in one parallel
        build, then runs their binaries as many at a time as there are cores,
        passing --gtest_filter to each when a pattern is given. With one target
        its output is shown as it runs; with more, each target's output goes to
        build-local/logs/TARGET.log, a line reports each target as it ends, and
        a failing target's last lines are shown. It fails when any target fails.
        build and test take single targets, as many as a change needs. A name
        that stands for every target, such as all, is refused: the rest of the
        suite is CI's.
run     builds the deltahdl binary and runs it with the arguments given.

Where CMake is not installed, build, test and run do their work in a container under Docker
Desktop. Its image is made from .claude/scripts/container/Dockerfile with the newest major
release of LLVM, and is made again when that release or the Dockerfile changes. The container
sees this repository and nothing else of the machine, so run takes only files inside it, named
from its top folder. Its programs run as the user who starts it and not as root, whom no file's
permissions hold back. What it builds stays in build-local/out, so that a later build goes on
from it.

The main working tree is never built: it may hold changes that are not HEAD.
Set DELTAHDL_LOCAL_CXX and DELTAHDL_LOCAL_CC to use another compiler, and
DELTAHDL_LOCAL_SANITIZERS=ON to build with ASan and UBSan as CI's test shards do.
"""

REPO = Path(__file__).resolve().parents[2]
ROOT = REPO / "build-local"
TREE = ROOT / "tree"
OUT = ROOT / "out"
LOGS = ROOT / "logs"
CONTAINER = Path(__file__).resolve().parent / "container"
IMAGE = "deltahdl-tools"
CXX = os.environ.get("DELTAHDL_LOCAL_CXX", "clang++")
CC = os.environ.get("DELTAHDL_LOCAL_CC", "clang")
SANITIZERS = os.environ.get("DELTAHDL_LOCAL_SANITIZERS", "OFF")
JOBS = str(os.cpu_count() or 4)
FAILED_LINES = 40
LIMIT = 50 * 10**9
PASSED_ON = (
    "DELTAHDL_GOOGLETEST_URL",
    "DELTAHDL_LOCAL_CC",
    "DELTAHDL_LOCAL_CXX",
    "DELTAHDL_LOCAL_SANITIZERS",
)
GROUP_OF_TARGETS = re.compile(
    r"all|install|test|(?:Continuous|Experimental|Nightly)\w*|.*\W.*", re.S
)
Part = str | Path


def run(cmd: Sequence[Part], cwd: Path | None = None) -> None:
    print("+ " + " ".join(str(part) for part in cmd), flush=True)
    result = subprocess.run([str(part) for part in cmd], cwd=cwd, check=False)
    if result.returncode != 0:
        sys.exit(
            f"command failed with exit code {result.returncode}: {' '.join(str(p) for p in cmd)}"
        )


def git(*args: str, cwd: Path = REPO) -> str:
    return subprocess.run(
        ["git", *args], cwd=cwd, check=True, capture_output=True, text=True
    ).stdout


def listed(printed: str) -> list[str]:
    return printed.split("\0")[:-1]


def tracked_by_name(rev: str) -> dict[str, list[str]]:
    names: dict[str, list[str]] = {}
    for path in listed(git("ls-tree", "-r", "-z", "--name-only", rev)):
        names.setdefault(Path(path).name, []).append(path)
    return names


def overlays(args: argparse.Namespace, rev: str) -> list[tuple[str, Path]]:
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
                sys.exit(
                    f"{src} is not a file; --stage lays only the files of {stage} over the tree, so"
                    " give each file under it with --file REPO_PATH=FILE instead"
                )
            matches = names.get(src.name, [])
            if len(matches) != 1:
                sys.exit(
                    f"{src} matches {len(matches)} tracked files ({', '.join(matches) or 'none'}); "
                    "give it with --file REPO_PATH=FILE instead"
                )
            pairs.append((matches[0], src))
    return pairs


def sync(args: argparse.Namespace) -> None:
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


def cached(key: str) -> str | None:
    for line in (OUT / "CMakeCache.txt").read_text().splitlines():
        if line.startswith(f"{key}:"):
            return line.split("=", 1)[1]
    return None


def output_of(cmd: Sequence[Part], purpose: str) -> str:
    result = subprocess.run(
        [str(part) for part in cmd], capture_output=True, text=True, check=False
    )
    if result.returncode != 0 or not result.stdout.strip():
        sys.exit(f"could not {purpose}: {' '.join(str(part) for part in cmd)} exited with code "
                 f"{result.returncode}: {result.stderr.strip()}")
    return result.stdout


def latest_release(repository: str) -> str:
    return output_of(["gh", "api", f"repos/{repository}/releases/latest", "--jq", ".tag_name"],
                     f"resolve the latest release of {repository}").strip()


def require_tree() -> None:
    if not (TREE / ".git").exists():
        sys.exit("build-local/tree does not exist yet: run sync first")


def resolve_googletest() -> None:
    if "DELTAHDL_GOOGLETEST_URL" not in os.environ:
        tag = latest_release("google/googletest")
        os.environ["DELTAHDL_GOOGLETEST_URL"] = (
            f"https://github.com/google/googletest/archive/refs/tags/{tag}.tar.gz"
        )
    print(f"googletest from {os.environ['DELTAHDL_GOOGLETEST_URL']}", flush=True)


def make_image() -> None:
    release = latest_release("llvm/llvm-project")
    major = release.removeprefix("llvmorg-").partition(".")[0]
    if not major.isdigit():
        sys.exit(f"the latest release of llvm/llvm-project, {release}, names no major version")
    run(["docker", "build", "--build-arg", f"LLVM_MAJOR={major}", "--tag", IMAGE, CONTAINER])


def in_container(arguments: Iterable[str]) -> NoReturn:
    require_tree()
    resolve_googletest()
    make_image()
    passed_on = [word for name in PASSED_ON for word in ("--env", name)]
    command = ["docker", "run", "--rm", "--init", "--user", f"{os.getuid()}:{os.getgid()}",
               "--volume", f"{REPO}:{REPO}", "--workdir", str(REPO), *passed_on,
               IMAGE, "python3", str(Path(__file__).resolve()), *arguments]
    print("+ " + " ".join(command), flush=True)
    sys.exit(subprocess.run(command, check=False).returncode)


def empty(folder: Path) -> None:
    for path in folder.iterdir():
        if path.is_dir() and not path.is_symlink():
            shutil.rmtree(path)
        else:
            path.unlink()


def held(folder: Path) -> int:
    return sum(path.lstat().st_size for path in folder.rglob("*"))


def linker() -> list[str]:
    return ["-DCMAKE_LINKER_TYPE=LLD"] if shutil.which("ld.lld") else []


def configure() -> None:
    require_tree()
    resolve_googletest()
    size = held(OUT)
    if size > LIMIT:
        print(
            f"build-local/out holds {size / 10**9:.1f} GB, more than the {LIMIT / 10**9:.1f} it may"
            " keep; emptying it and configuring it afresh",
            flush=True,
        )
        empty(OUT)
    chosen = shutil.which(CXX) or CXX
    generator = "Ninja" if shutil.which("ninja") else "Unix Makefiles"
    if (OUT / "CMakeCache.txt").exists():
        compiler, made_with = cached("CMAKE_CXX_COMPILER"), cached("CMAKE_GENERATOR")
        if compiler == chosen and made_with == generator:
            run(["cmake", "-S", TREE, "-B", OUT, *linker()])
            return
        print(
            f"build-local/out was configured with {compiler} and {made_with}; configuring it afresh"
            f" with {chosen} and {generator}",
            flush=True,
        )
        empty(OUT)
    run(["cmake", "-S", TREE, "-B", OUT, "-G", generator,
         f"-DCMAKE_CXX_COMPILER={chosen}", f"-DCMAKE_C_COMPILER={CC}",
         "-DCMAKE_BUILD_TYPE=Debug",
         "-DCMAKE_CXX_FLAGS_DEBUG=-gline-tables-only",
         "-DCMAKE_C_FLAGS_DEBUG=-gline-tables-only",
         f"-DDELTAHDL_SANITIZERS={SANITIZERS}", *linker()])


def single_targets(names: Iterable[str]) -> list[str]:
    targets = list(dict.fromkeys(names))
    groups = [name for name in targets if GROUP_OF_TARGETS.fullmatch(name)]
    if groups:
        sys.exit(
            f"{', '.join(groups)} may stand for every target; name single ones, such as deltahdl or"
            " test_simulator_subclause_07_04_04d"
        )
    return targets


def build(targets: Iterable[str]) -> None:
    configure()
    run(["cmake", "--build", OUT, "--parallel", JOBS, "--target", *targets])


def binaries() -> Mapping[str, list[Path]]:
    named: dict[str, list[Path]] = {}
    for path in OUT.rglob("*"):
        if path.is_file() and os.access(path, os.X_OK):
            named.setdefault(path.name, []).append(path)
    return named


def binary(target: str, built: Mapping[str, list[Path]]) -> Path:
    found = built.get(target, [])
    if len(found) != 1:
        sys.exit(f"found {len(found)} binaries named {target} under build-local/out")
    return found[0]


def gtest_command(path: Path, pattern: str | None) -> list[Part]:
    return [path, f"--gtest_filter={pattern}"] if pattern else [path]


def run_logged(target: str, cmd: Sequence[Part]) -> tuple[str, int, Path]:
    log = LOGS / f"{target}.log"
    with log.open("w") as out:
        result = subprocess.run([str(part) for part in cmd], cwd=Path(cmd[0]).parent, stdout=out,
                                stderr=subprocess.STDOUT, check=False)
    return target, result.returncode, log


def report(target: str, code: int, log: Path) -> bool:
    lines = log.read_text(errors="replace").splitlines()
    if code == 0:
        summary = next(
            (line for line in reversed(lines) if "[  PASSED  ]" in line), "no PASSED line"
        )
        print(f"passed: {target} {summary}", flush=True)
        return True
    print(
        f"FAILED: {target} (exit code {code}); its last {FAILED_LINES} lines, all of them in"
        f" {log}:",
        flush=True,
    )
    for line in lines[-FAILED_LINES:]:
        print(f"  {line}", flush=True)
    return False


def test(args: argparse.Namespace) -> None:
    targets = single_targets(args.targets)
    build(targets)
    built = binaries()
    commands = {target: gtest_command(binary(target, built), args.filter) for target in targets}
    if len(targets) == 1:
        cmd = commands[targets[0]]
        run(cmd, cwd=Path(cmd[0]).parent)
        return
    LOGS.mkdir(parents=True, exist_ok=True)
    print(f"running {len(targets)} test binaries, {JOBS} at a time", flush=True)
    failed = []
    with ThreadPoolExecutor(max_workers=int(JOBS)) as pool:
        futures = [pool.submit(run_logged, target, cmd) for target, cmd in commands.items()]
        for future in as_completed(futures):
            target, code, log = future.result()
            if not report(target, code, log):
                failed.append(target)
    if failed:
        sys.exit(
            f"{len(failed)} of {len(targets)} test targets failed: {', '.join(sorted(failed))}"
        )
    print(f"all {len(targets)} test targets passed", flush=True)


def deltahdl(arguments: Iterable[str]) -> None:
    build(["deltahdl"])
    run([binary("deltahdl", binaries()), *arguments])


def built_here() -> bool:
    return shutil.which("cmake") is not None


def main() -> None:
    if sys.argv[1:2] == ["run"]:
        if not built_here():
            in_container(sys.argv[1:])
        deltahdl(sys.argv[2:])
        return
    parser = argparse.ArgumentParser(
        description=USAGE, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    sub = parser.add_subparsers(dest="command", required=True)
    p_sync = sub.add_parser("sync")
    p_sync.add_argument("--rev", default="HEAD")
    p_sync.add_argument("--file", action="append")
    p_sync.add_argument("--stage", action="append")
    p_build = sub.add_parser("build")
    p_build.add_argument("targets", nargs="+")
    p_test = sub.add_parser("test")
    p_test.add_argument("targets", nargs="+")
    p_test.add_argument("--filter")
    sub.add_parser("run")
    args = parser.parse_args()
    if args.command == "sync":
        sync(args)
        return
    single_targets(args.targets)
    if not built_here():
        in_container(sys.argv[1:])
    if args.command == "build":
        build(single_targets(args.targets))
    else:
        test(args)


if __name__ == "__main__":
    main()
