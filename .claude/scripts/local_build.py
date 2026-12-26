import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from collections.abc import Iterable, Mapping, Sequence
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

USAGE = """Build and run deltahdl locally from a clean checkout of a commit, with stage copies \
laid over it.

python3 .claude/scripts/local_build.py sync [--rev REV] [--file REPO_PATH=FILE ...] [--stage DIR]
python3 .claude/scripts/local_build.py build TARGET ...
python3 .claude/scripts/local_build.py test TARGET ... [--filter GTEST_PATTERN]
python3 .claude/scripts/local_build.py tidy [--since REV] [PATH ...]
python3 .claude/scripts/local_build.py run [ARG ...]

sync    points the worktree build-local/tree at REV (HEAD by default), discards every
        change in it, then copies each FILE over REPO_PATH. --stage DIR copies every file
        of DIR over the tracked path that has the same base name, and fails when DIR holds
        anything but files or a base name matches no tracked file or more than one.
build   configures build-local/out (Debug, as CI's unit builds, with the clang++ of
        Homebrew's plain llvm formula, the newest LLVM release, which CI's
        install-llvm also installs, and with Ninja, so that every target named
        builds in one parallel build; later runs regenerate it so a synced
        CMakeLists.txt takes effect, and configure it afresh when the compiler
        changes or when it was made with another generator) and builds the named
        CMake targets, such as deltahdl or test_simulator_subclause_07_04_04d.
        googletest comes from its latest release, resolved with gh as CI's
        resolve-googletest does, unless DELTAHDL_GOOGLETEST_URL is set.
test    builds every unit or integration test target named in one parallel
        build, then runs their binaries as many at a time as there are cores,
        passing --gtest_filter to each when a pattern is given. With one target
        its output is shown as it runs; with more, each target's output goes to
        build-local/logs/TARGET.log, a line reports each target as it ends, and
        a failing target's last lines are shown. It fails when any target fails.
        build and test take single targets, those a change touches, and at most
        60 of them a call. A name that stands for every target, such as all, is
        refused: the rest of the suite is CI's.
tidy    runs clang-tidy over the PATHs given or, without any, over every file of
        src/, test/ and lib/cpp/ that build-local/tree changes from REV
        (origin/main by default), with CI's options: etc/clang_tidy/src.yml for
        src/ and test_src.yml for the rest. A changed header is linted through
        its own .cpp, or else through the first .cpp that includes it, itself or
        through the fewest other headers, which does not check the header's own
        includes. So each changed header of src/ and lib/cpp/ is also checked as
        CI's clang-include-cleaner-headers job checks it, and any include
        clang-include-cleaner would add or remove fails.
        It lints with CI's toolchain, not this machine's, so that the two agree:
        a container, built from lint.Dockerfile beside this script, holds the
        Ubuntu release ubuntu-latest names, the newest g++ its runner carries
        and the LLVM build apt.llvm.org serves, each looked up on every call, so
        a newer one rebuilds the image. Docker must be running. As many files
        and headers are checked at a time as Docker has cores and memory for, a
        gigabyte each. The compile commands are in build-local/lint.
run     builds the deltahdl binary and runs it with the arguments given.

The main working tree is never built: it may hold changes that are not HEAD.
Set DELTAHDL_LOCAL_CXX and DELTAHDL_LOCAL_CC to use another compiler, and
DELTAHDL_LOCAL_SANITIZERS=ON to build with ASan and UBSan as CI's test shards do.
"""

REPO = Path(__file__).resolve().parents[2]
ROOT = REPO / "build-local"
TREE = ROOT / "tree"
OUT = ROOT / "out"
LINT = ROOT / "lint"
LOGS = ROOT / "logs"
CXX = os.environ.get("DELTAHDL_LOCAL_CXX", "/opt/homebrew/opt/llvm/bin/clang++")
CC = os.environ.get("DELTAHDL_LOCAL_CC", "/opt/homebrew/opt/llvm/bin/clang")
SANITIZERS = os.environ.get("DELTAHDL_LOCAL_SANITIZERS", "OFF")
JOBS = str(os.cpu_count() or 4)
FAILED_LINES = 40
MOST_TARGETS = 60
GROUP_OF_TARGETS = re.compile(
    r"all|install|test|(?:Continuous|Experimental|Nightly)\w*|.*\W.*", re.S
)
LINT_DOCKERFILE = Path(__file__).resolve().parent / "lint.Dockerfile"
LINT_IMAGE = "deltahdl-lint"
LINT_LABEL = "deltahdl-lint=image"
LINT_PLATFORM = "linux/amd64"
LINT_JOB_BYTES = 10**9
LINTED = ("src/", "test/", "lib/cpp/")
CLEANED = ("src/", "lib/cpp/")
NOT_CLEANED = {"src/simulator/vpi_user.h"}
INCLUDE = re.compile(r'^\s*#\s*include\s+"([^"]+)"', re.M)
Part = str | Path
TIDY_ARGS = ["-extra-arg=-ferror-limit=0", "-extra-arg=-w", "-warnings-as-errors=*", "-quiet"]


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


def configure() -> None:
    require_tree()
    resolve_googletest()
    generator = "Ninja" if shutil.which("ninja") else "Unix Makefiles"
    if (OUT / "CMakeCache.txt").exists():
        compiler, made_with = cached("CMAKE_CXX_COMPILER"), cached("CMAKE_GENERATOR")
        if compiler == CXX and made_with == generator:
            run(["cmake", "-S", TREE, "-B", OUT])
            return
        print(
            f"build-local/out was configured with {compiler} and {made_with}; configuring it afresh"
            f" with {CXX} and {generator}",
            flush=True,
        )
        shutil.rmtree(OUT)
    run(["cmake", "-S", TREE, "-B", OUT, "-G", generator,
         f"-DCMAKE_CXX_COMPILER={CXX}", f"-DCMAKE_C_COMPILER={CC}",
         "-DCMAKE_BUILD_TYPE=Debug",
         "-DCMAKE_CXX_FLAGS_DEBUG=-gline-tables-only",
         "-DCMAKE_C_FLAGS_DEBUG=-gline-tables-only",
         f"-DDELTAHDL_SANITIZERS={SANITIZERS}"])


def single_targets(names: Iterable[str]) -> list[str]:
    targets = list(dict.fromkeys(names))
    groups = [name for name in targets if GROUP_OF_TARGETS.fullmatch(name)]
    if groups:
        sys.exit(
            f"{', '.join(groups)} may stand for every target; name single ones, such as deltahdl or"
            " test_simulator_subclause_07_04_04d"
        )
    if len(targets) > MOST_TARGETS:
        sys.exit(
            f"{len(targets)} targets are more than the {MOST_TARGETS} a call may build on this"
            " machine; name those the change touches, and CI builds and tests the rest"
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


def lint_jobs() -> int:
    answer = output_of(["docker", "info", "--format", "{{.NCPU}} {{.MemTotal}}"],
                       "reach Docker, which tidy lints in (docker desktop start starts it)")
    cores, memory = (int(part) for part in answer.split())
    if not cores or not memory:
        sys.exit(
            f"Docker reports {cores} cores and {memory} bytes of memory, so it is not running; "
            "start it with: docker desktop start"
        )
    return max(1, min(cores, memory // LINT_JOB_BYTES))


def runner_file(path: str) -> str:
    return output_of(["gh", "api", f"repos/actions/runner-images/{path}", "-H",
                      "Accept: application/vnd.github.raw+json"], "read what CI's runner holds")


def runner_ubuntu() -> str:
    named: list[str] = re.findall(
        r"^\| Ubuntu (\d+\.\d+)<br>.*`ubuntu-latest`", runner_file("readme"), re.M
    )
    if len(named) != 1:
        sys.exit(
            f"the README of actions/runner-images names {len(named)} Ubuntu releases as"
            " ubuntu-latest, not one"
        )
    return named[0]


def runner_gxx(ubuntu: str) -> str:
    toolset = json.loads(
        runner_file(f"contents/images/ubuntu/toolsets/toolset-{ubuntu.replace('.', '')}.json")
    )
    versions: list[str] = toolset["gcc"]["versions"]
    return max(versions, key=lambda package: int(package.rsplit("-", 1)[1]))


def build_lint_stage(stage: str, arguments: Mapping[str, str]) -> None:
    flags = [
        flag for name, value in arguments.items() for flag in ("--build-arg", f"{name}={value}")
    ]
    run([
        "docker",
        "build",
        "--pull",
        "--progress=plain",
        "--platform",
        LINT_PLATFORM,
        "--target",
        stage,
        *flags,
        "-t",
        f"{LINT_IMAGE}:{stage}",
        "-f",
        LINT_DOCKERFILE,
        LINT_DOCKERFILE.parent,
    ])


def served_llvm(major: str) -> str:
    script = ("apt-get update -o Dir::Etc::sourcelist=/etc/apt/sources.list.d/llvm.list "
              "-o Dir::Etc::sourceparts=- >&2 && apt-cache policy \"$1\"")
    policy = output_of(
        [
            "docker",
            "run",
            "--rm",
            "--platform",
            LINT_PLATFORM,
            f"{LINT_IMAGE}:base",
            "sh",
            "-c",
            script,
            "sh",
            f"clang-tidy-{major}",
        ],
        "ask apt.llvm.org for its LLVM build",
    )
    candidate = re.search(r"^  Candidate: (\d\S*)$", policy, re.M)
    if candidate is None:
        sys.exit(f"apt.llvm.org serves no clang-tidy-{major} for this Ubuntu: {policy.strip()}")
    return candidate.group(1)


def build_lint_image() -> None:
    ubuntu = runner_ubuntu()
    release = latest_release("llvm/llvm-project")
    major = re.fullmatch(r"llvmorg-(\d+)\..*", release)
    if major is None:
        sys.exit(f"LLVM's latest release is tagged {release}, which names no major version")
    arguments = {"UBUNTU": ubuntu, "GXX": runner_gxx(ubuntu), "LLVM_MAJOR": major.group(1)}
    build_lint_stage("base", arguments)
    arguments["LLVM_VERSION"] = served_llvm(major.group(1))
    build_lint_stage("lint", arguments)
    run(["docker", "image", "prune", "--force", "--filter", f"label={LINT_LABEL}"])
    print(
        "linting with " + ", ".join(f"{name} {value}" for name, value in arguments.items()),
        flush=True,
    )


def in_lint_image(*cmd: Part) -> list[Part]:
    return [
        "docker",
        "run",
        "--rm",
        "--init",
        "--platform",
        LINT_PLATFORM,
        "-v",
        f"{ROOT}:{ROOT}",
        "-w",
        TREE,
        "-e",
        "DELTAHDL_GOOGLETEST_URL",
        f"{LINT_IMAGE}:lint",
        *cmd,
    ]


def configure_lint() -> None:
    resolve_googletest()
    run(
        in_lint_image(
            "cmake",
            "--fresh",
            "-S",
            TREE,
            "-B",
            LINT,
            "-G",
            "Ninja",
            "-DCMAKE_CXX_COMPILER=clang++",
        )
    )


def changed_paths(since: str) -> list[str]:
    rev = git("rev-parse", since).strip()
    changed = listed(git("diff", "-z", "--name-only", rev, cwd=TREE))
    changed += listed(git("ls-files", "-z", "--others", "--exclude-standard", cwd=TREE))
    return sorted({path for path in changed if path.startswith(LINTED) and (TREE / path).is_file()})


def spelled_includes(paths: Iterable[str]) -> dict[str, list[str]]:
    return {
        path: INCLUDE.findall((TREE / path).read_text(errors="replace")) for path in sorted(paths)
    }


def including(frontier: Iterable[str], spelled: Mapping[str, Sequence[str]]) -> list[str]:
    named = {suffix for path in frontier for suffix in path_suffixes(path)}
    return [path for path, includes in spelled.items() if named.intersection(includes)]


def path_suffixes(path: str) -> list[str]:
    parts = path.split("/")
    return ["/".join(parts[index:]) for index in range(len(parts))]


def including_unit(
    header: str, in_units: Mapping[str, Sequence[str]], in_headers: Mapping[str, Sequence[str]]
) -> str | None:
    frontier, left = [header], dict(in_headers)
    while frontier:
        found = including(frontier, in_units)
        if found:
            return found[0]
        frontier = including(frontier, left)
        for path in frontier:
            del left[path]
    return None


def tidy_units(paths: Iterable[str]) -> list[str]:
    database = json.loads((LINT / "compile_commands.json").read_text())
    units = sorted({
        str(Path(entry["file"]).resolve().relative_to(TREE.resolve()))
        for entry in database
        if Path(entry["file"]).resolve().is_relative_to(TREE.resolve())
    })
    known = set(units)
    in_units = spelled_includes(units)
    in_headers = spelled_includes(
        path.relative_to(TREE).as_posix()
        for folder in LINTED
        for path in (TREE / folder).rglob("*.h")
    )
    chosen = set()
    for path in paths:
        if path.endswith(".cpp"):
            if path not in known:
                sys.exit(
                    f"{path} has no compile command in build-local/lint, so clang-tidy cannot"
                    " lint it"
                )
            chosen.add(path)
        elif path.endswith(".h"):
            sibling = path[:-2] + ".cpp"
            unit = sibling if sibling in known else including_unit(path, in_units, in_headers)
            if unit is None:
                sys.exit(
                    f"no file with a compile command includes {path}, so clang-tidy cannot lint it"
                )
            print(f"{path} is linted through {unit}", flush=True)
            chosen.add(unit)
    return sorted(chosen)


def write_header_database(headers: Iterable[str]) -> None:
    database = json.loads((LINT / "compile_commands.json").read_text())
    tests = [
        entry
        for entry in database
        if re.search(r"/test/src/(unit|integration)/.*\.cpp$", entry["file"])
    ]
    if not tests:
        sys.exit(
            "build-local/lint holds no compile command of a test, whose flags CI checks each header"
            " with"
        )
    flags, found = re.subn(r" -o \S+ -c \S+$", "", tests[0]["command"])
    if found != 1:
        sys.exit(f"the compile command does not end in -o and -c: {tests[0]['command']}")
    entries = [{"directory": tests[0]["directory"], "file": str(TREE / header),
                "command": f"{flags} -x c++ -c {TREE / header}"} for header in headers]
    (LINT / "headers").mkdir(exist_ok=True)
    (LINT / "headers/compile_commands.json").write_text(json.dumps(entries, indent=2))


def check_header(header: str) -> tuple[str, int, str]:
    cmd = in_lint_image(
        "clang-include-cleaner", "-p", LINT / "headers", "--print=changes", TREE / header
    )
    result = subprocess.run(
        [str(part) for part in cmd],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        check=False,
    )
    return header, result.returncode, result.stdout.strip()


def clean_headers(headers: Sequence[str], jobs: int) -> list[str]:
    write_header_database(headers)
    print(
        f"clang-include-cleaner --print=changes over {len(headers)} header(s), {jobs} at a time",
        flush=True,
    )
    failed = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for header, code, output in pool.map(check_header, headers):
            if code == 0 and not output:
                print(f"{header}: includes match uses", flush=True)
                continue
            print(f"{header}: includes do not match uses (exit code {code}):\n{output}", flush=True)
            failed.append(header)
    return failed


def tidy(args: argparse.Namespace) -> None:
    require_tree()
    paths = sorted(set(args.paths)) if args.paths else changed_paths(args.since)
    jobs = lint_jobs()
    build_lint_image()
    configure_lint()
    units = tidy_units(paths)
    if not units:
        sys.exit("no .cpp or .h file of src/, test/ or lib/cpp/ to lint")
    groups = {"etc/clang_tidy/src.yml": [u for u in units if u.startswith("src/")],
              "etc/clang_tidy/test_src.yml": [u for u in units if not u.startswith("src/")]}
    failed = []
    for config, group in groups.items():
        if not group:
            continue
        print(
            f"clang-tidy with {config} over {len(group)} file(s), {jobs} at a time:"
            f" {', '.join(group)}",
            flush=True,
        )
        cmd = in_lint_image(
            "run-clang-tidy",
            "-p",
            LINT,
            "-j",
            str(jobs),
            f"-config-file={TREE / config}",
            *TIDY_ARGS,
            *[re.escape(str((TREE / unit).resolve())) + "$" for unit in group],
        )
        print("+ " + " ".join(str(part) for part in cmd), flush=True)
        if subprocess.run([str(part) for part in cmd], check=False).returncode != 0:
            failed.append(f"clang-tidy reported findings under {config}")
    headers = [
        path
        for path in paths
        if path.endswith(".h") and path.startswith(CLEANED) and path not in NOT_CLEANED
    ]
    unclean = clean_headers(headers, jobs) if headers else []
    if unclean:
        failed.append(f"clang-include-cleaner would change the includes of {', '.join(unclean)}")
    if failed:
        sys.exit("; ".join(failed))
    print(f"clang-tidy found nothing in {len(units)} file(s), and clang-include-cleaner nothing in "
          f"{len(headers)} header(s)", flush=True)


def deltahdl(arguments: Iterable[str]) -> None:
    build(["deltahdl"])
    run([binary("deltahdl", binaries()), *arguments])


def main() -> None:
    if sys.argv[1:2] == ["run"]:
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
    p_tidy = sub.add_parser("tidy")
    p_tidy.add_argument("--since", default="origin/main")
    p_tidy.add_argument("paths", nargs="*")
    sub.add_parser("run")
    args = parser.parse_args()
    if args.command == "sync":
        sync(args)
    elif args.command == "build":
        build(single_targets(args.targets))
    elif args.command == "test":
        test(args)
    else:
        tidy(args)


if __name__ == "__main__":
    main()
