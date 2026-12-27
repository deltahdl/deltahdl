from pathlib import Path

import pytest

import commit_files
import written_files

ROOT = Path("/repository")
S = "src/main.cpp"
SCRIPT = "python3 - <<'EOF'\nopen('/tmp/a', 'w').write('x')\nEOF"
LISTED = SCRIPT.replace("'x'", "open('/tmp/list').read()")


def written(command: str, cwd: Path = ROOT) -> list[str]:
    return written_files.written_scope_paths(command, cwd, ROOT)


@pytest.mark.parametrize("command", [
    f"cat {S}",
    f"grep -n foo {S} | wc -l",
    f"grep '>' {S}",
    f'grep ">" {S}',
    f"grep \\> {S}",
    f"echo $(date); grep 'rm ' {S}",
    f"echo $(date); docker run --rm img lint {S}",
    f"python3 x.py; docker run --rm img lint {S}",
    f"gh issue edit 1 --title '2 sides of {S}'; {SCRIPT}",
    f"grep -n foo {S} | head -5; {SCRIPT}",
    f"cat {S} # rm {S}",
    f"cat {S} 2>/dev/null >&2",
    f"n=$(wc -l < {S}); echo $n",
    f"diff <(sort {S}) <(git show HEAD:{S})",
    f"case $(uname) in Darwin) cat {S};; *) ls;; esac",
    f"((x = 1 << 3)); cat {S}",
    f"timeout 5 grep rm {S}",
    f"cat > /tmp/notes.md <<'EOF'\nrm {S} $(rm {S})\nEOF",
    f"git commit -m \"$(cat <<'EOF'\nrm {S}\nEOF\n)\"",
    f"git -C src diff {S}",
    "git checkout",
    "git",
    f"cp {S}",
    f"cp {S} /tmp/a.cpp",
    f"cp -t /tmp {S}",
    f"cp --target-directory=/tmp {S}",
    f"sed s/a/b/ {S}",
    "sed -i s/a/b/ README.md",
    f"clang-format {S}",
    "rm scripts/tool.py",
    "rm ../elsewhere/src/main.cpp",
    "echo hi > ''",
    "cd /tmp && rm main.cpp",
    "cd && rm src/main.cpp",
    "cd /tmp && cd - && ls",
    "env -u X",
    f"git restore --staged {S}",
    f"git restore {S} -qS",
    f"git restore --staged -- $F {S}",
    f"F={S}; git restore --staged $F",
    "git -C src restore --staged main.cpp",
    f"git restore --staged {S}; {SCRIPT}",
    f"git rm -n {S}",
    "git rm -rn src",
    f"git mv --dry-run {S} a",
])
def test_a_command_that_changes_no_source_file_names_none(command: str) -> None:
    assert written(command) == []


@pytest.mark.parametrize("command", [
    f"rm {S}",
    f"/bin/rm -f {S}",
    f"rm /repository/{S}",
    f"rm src/../{S}",
    f"r\"m\" {S}",
    f"unlink {S}",
    f"git rm {S}",
    "git -C src rm main.cpp",
    f"git -c a=b checkout HEAD -- {S}",
    f"mv {S} /tmp/a",
    f"cp /tmp/a {S}",
    "cp -t src /tmp/main.cpp",
    "cp --target-directory=src /tmp/main.cpp",
    f"echo x | tee {S}",
    f"sed -i '' s/a/b/ {S}",
    f"sed --in-place -e s/a/b/ {S}",
    f"sed -i -es/a/b/ {S}",
    f"clang-format -i {S}",
    f"echo x > {S}",
    f"echo x >| {S}",
    f"echo x &> {S}",
    f"echo $(rm {S})",
    f"echo `rm {S}`",
    f"cat <(rm {S})",
    f"cat <<EOF\n$(rm {S})\nEOF",
    f"echo a # note\nrm {S}",
    f"(rm {S})",
    f"if true; then rm {S}; fi",
    f"X=1 rm {S}",
    f"timeout -k 3 5 rm {S}",
    f"sudo -u me rm {S}",
    f"env -u X A=1 rm {S}",
    f"docker run --rm img rm {S}",
    f"python3 -c \"open('{S}', 'w')\"",
    f"cat {S}; python3 -c \"open('{S}', 'w')\"",
    f"cat a; python3 - <<'EOF'\nopen('{S}', 'w')\nEOF",
    f"cat a; python3 - {S} <<'EOF'\nimport sys\nopen(sys.argv[1], 'w')\nEOF",
    f"F={S} {SCRIPT}",
    f"F={S}; {SCRIPT}",
    f"echo {S} > /tmp/list; {LISTED}",
    f"echo {S} | {SCRIPT}",
    f"rm {S}; {SCRIPT}",
    f"$(echo rm -f) {S}",
    f"rm {S}\necho 'unclosed",
    f"echo 'unclosed; rm {S}",
    "cd src && rm main.cpp",
    "cd src; rm main.cpp",
    "cd /tmp; rm src/main.cpp",
    "cd /tmp || rm src/main.cpp",
    "cd /tmp | rm src/main.cpp",
    "! cd /tmp && rm src/main.cpp",
    "(cd /tmp); rm src/main.cpp",
    "cd src; cd /tmp; cd -; rm main.cpp",
    "cd src; cd /tmp; popd; rm main.cpp",
    "pushd src; rm main.cpp",
    "cd /tmp; pushd +1; rm src/main.cpp",
    "cd ''; rm src/main.cpp",
    ") rm src/main.cpp",
    f"git restore --staged --worktree {S}",
    f"git restore -SW {S}",
    f"git restore -- --staged {S}",
    f"git restore --staged --source=HEAD~1 {S}",
    f"git restore --staged $X {S}",
    f"X=-W; git restore --staged $X {S}",
    f"X=--staged; git restore $X {S}",
    f"git restore --staged {{-W,}} {S}",
    f"git restore --staged {S}; git restore {S}",
    f"git restore {S}; {SCRIPT}",
    f"git rm --cached {S}",
    f"git rm -n --no-dry-run {S}",
    f"git rm -n {S} | xargs rm",
    f"git mv -- -n {S}",
    f"git update-index --refresh {S}",
])
def test_a_command_that_changes_a_source_file_names_it(command: str) -> None:
    assert S in written(command) or "src" in written(command)


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("rm -r src", ["src"]),
        ("rm -r .", []),
        (
            "rm src/a.cpp lib/cpp/b.h test/src/unit/c.cpp",
            ["src/a.cpp", "lib/cpp/b.h", "test/src/unit/c.cpp"],
        ),
    ],
)
def test_each_source_file_is_named_from_the_repository_folder(
    command: str, expected: list[str]
) -> None:
    assert written(command) == expected


@pytest.mark.parametrize(
    "command",
    [
        "rm ~nosuchuser/x",
        "mv ~nosuchuser/x /tmp",
        "cp a ~nosuchuser/x",
        "echo hi > ~nosuchuser/x",
        "git restore ~nosuchuser/x",
        "cd ~nosuchuser && rm x",
        "D=~nosuchuser; rm $D/x",
    ],
)
def test_the_home_of_an_unknown_user_is_a_folder_of_that_name_in_the_current_one(
    command: str,
) -> None:
    assert [written(command), written(command, ROOT / "src")] == [[], ["src/~nosuchuser/x"]]


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        ("rm -r *", ["lib", "src", "test"]),
        ("rm -r s*", ["src"]),
        ("rm */main.cpp", [S]),
        ("rm {src,lib}/main.cpp", [S]),
        ("sed -i.bak s/a/b/ {src,lib/cpp}/*", ["src/*", "lib/cpp/*"]),
        ("mv s*/a.cpp /tmp", ["src/a.cpp"]),
        ("cp /tmp/a.cpp s*", ["src"]),
        ("tee {src,docs}/a < b", ["src/a"]),
        ("echo x > sr?/main.cpp", [S]),
        ("clang-format -i [a-z]rc/*.h", ["src/*.h"]),
        ("git rm -r s*", ["src"]),
        ("git mv {src,docs}/a b", ["src/a"]),
        ("git restore '*.cpp'", ["src", "lib/cpp", "test/src"]),
        ("git restore '*'", ["src", "lib/cpp", "test/src"]),
        ("git checkout -- 'te*.cpp'", ["test/src"]),
        ("git rm 'src/*.cpp'", ["src"]),
    ],
)
def test_a_pattern_that_can_stand_for_a_source_folder_names_it(
    command: str, expected: list[str]
) -> None:
    assert written(command) == expected


@pytest.mark.parametrize(
    "command",
    [
        "rm *.log",
        "cp /tmp/*.md .",
        "rm {docs,scripts}/a",
        "git restore 'docs/*.md'",
        "cd /tmp && rm -r *",
        "cd scripts && rm -r * && git restore '*.py'",
    ],
)
def test_a_pattern_that_can_stand_for_no_source_folder_names_none(command: str) -> None:
    assert written(command) == []


FOLDER_OPTIONS = (
    "-t {0}",
    "-t{0}",
    "-ft {0}",
    "-ft{0}",
    "--target-directory={0}",
    "--target-directory {0}",
    "--target={0}",
    "--target {0}",
)


@pytest.mark.parametrize("option", FOLDER_OPTIONS)
@pytest.mark.parametrize("program", ["cp", "mv"])
@pytest.mark.parametrize(("folder", "expected"), [("src", ["src"]), ("/tmp", [])])
def test_the_folder_an_option_names_is_where_the_files_go(
    program: str, option: str, folder: str, expected: list[str]
) -> None:
    assert written(f"{program} {option.format(folder)} /tmp/a.cpp") == expected


@pytest.mark.parametrize("option", FOLDER_OPTIONS)
def test_a_file_moved_into_a_folder_an_option_names_leaves_its_own(option: str) -> None:
    assert written(f"mv {option.format('/tmp')} {S}") == [S]


@pytest.mark.parametrize(
    "command", [f"cp -S src {S} /tmp/a", f"cp --suffix src {S} /tmp/a", f"cp -- -t src {S} /tmp/a"]
)
def test_the_value_of_another_option_is_no_folder(command: str) -> None:
    assert written(command) == []


def test_a_patch_under_the_home_of_an_unknown_user_is_unread_where_there_is_none() -> None:
    assert written("patch -p1 < ~nosuchuser/x") == [commit_files.UNREAD_PATCH]


def test_a_command_is_read_from_the_folder_it_starts_in() -> None:
    assert written("rm main.cpp", ROOT / "src") == [S]


@pytest.mark.parametrize(("command", "expected"), [
    ("D=src; rm $D/main.cpp", S),
    ("D=src; rm ${D}/main.cpp", S),
    ("D=src/main.cpp; rm $D", S),
    ("D=src; cd $D; rm main.cpp", S),
    ("D=src; cd $D; rm main.cpp; echo $(date)", S),
    ("T=main; sed -i '' s/a/b/ src/$T.cpp", S),
    ("D=/tmp/a && cd \"$D\"; rm src/main.cpp", S),
    ("rm $D/main.cpp", f"${{D}}/main.cpp{commit_files.UNNAMED}"),
    ("rm $1", f"$1{commit_files.UNNAMED}"),
    ("echo x > $(mktemp)", f"$(){commit_files.UNNAMED}"),
    ("D=/tmp/a; D=src; rm $D/main.cpp", f"${{D}}/main.cpp{commit_files.UNNAMED}"),
    ("rm src/$n.cpp", f"src/${{n}}.cpp{commit_files.UNNAMED}"),
    ("rm s$n", f"s${{n}}{commit_files.UNNAMED}"),
    ("rm /tmp/$n/../a", f"/tmp/${{n}}/../a{commit_files.UNNAMED}"),
    ("cd $D; rm out$n", f"out${{n}}{commit_files.UNNAMED}"),
    ("cd $D; rm main.cpp", f"main.cpp{commit_files.UNRESOLVED}"),
    ("cd $D; rm main.cpp; echo $(date)", f"main.cpp{commit_files.UNRESOLVED}"),
    ("cd $(mktemp -d); rm main.cpp", f"main.cpp{commit_files.UNRESOLVED}"),
    ("source x; rm main.cpp", f"main.cpp{commit_files.UNRESOLVED}"),
])
def test_a_file_a_variable_names_is_found_or_reported_as_unknown(
    command: str, expected: str
) -> None:
    assert expected in written(command)


@pytest.mark.parametrize("command", [
    "S=/tmp/notes; cd $S; echo hi > a.txt",
    "S=/tmp/notes; echo hi > $S/a.txt",
    f"S=/tmp/notes; cp {S} $S/a.cpp",
    "S=/tmp/notes; for n in 1 2; do echo $n > $S/$n.md; done",
    "cd $S; echo hi > /tmp/a.txt",
    "for n in 1 2; do echo hi > build/$n.log; done",
    "D=build; cd $D && rm -r src",
])
def test_a_variable_that_leads_elsewhere_is_harmless(command: str) -> None:
    assert written(command) == []


@pytest.mark.parametrize(
    ("command", "expected"),
    [
        (f"git apply <<'EOF'\n--- a/{S}\n+++ b/{S}\nEOF", [S]),
        (
            "git apply --directory=src <<'EOF'\n--- a/main.cpp\n+++ b/main.cpp\nEOF",
            [S, "src/a/main.cpp", "src/b/main.cpp"],
        ),
        ("git apply --stat x.patch", []),
        ("git am --show-current-patch", []),
        ("git am --continue", [commit_files.UNREAD_PATCH]),
        ("git apply /no/such.patch", [commit_files.UNREAD_PATCH]),
        ("git apply < /no/such.patch", [commit_files.UNREAD_PATCH]),
        ('git apply <<< "$(cat x)"', [commit_files.UNREAD_PATCH]),
        (f"git apply <<< '--- a/{S}'", [S]),
        ("git apply <<EOF\n$(cat x)\nEOF", [commit_files.UNREAD_PATCH]),
        ("git apply <<'EOF'\n--- /dev/null\n+++ b/README.md\nEOF", []),
        ("patch --dry-run -p1 < x", []),
        (f"patch {S} <<'EOF'\n--- a/x\n+++ b/x\nEOF", [S]),
        (f"patch -p1 -o {S} <<'EOF'\n--- a/x\n+++ b/x\nEOF", [S]),
        (f"patch -p1 --output={S} --verbose <<'EOF'\n--- a/x\n+++ b/x\nEOF", [S]),
        ("patch -d src -p1 <<'EOF'\nrename from main.cpp\nEOF", [S]),
        ("patch -i /no/such.patch", [commit_files.UNREAD_PATCH]),
        ("cd $D; git apply x.patch", [commit_files.UNREAD_PATCH]),
    ],
)
def test_a_patch_writes_the_files_it_names(command: str, expected: list[str]) -> None:
    assert written(command) == expected


@pytest.mark.parametrize("command", [
    f"cat > /tmp/notes.md <<'EOF'\nrm {S}\nEOF\npython3 a.py",
    f"echo {S} > /tmp/list; {SCRIPT}",
    f"git commit -m 'It was rm {S}'; python3 a.py",
    f"git commit -F - <<'EOF'\nIt was rm {S}\nEOF\npython3 a.py",
])
def test_a_text_that_nothing_runs_writes_no_source_file(command: str) -> None:
    assert not written_files.written_scope_paths(command, ROOT, ROOT)


@pytest.mark.parametrize("command", [
    f"cat > /tmp/a.rb <<'EOF'\nsystem 'rm {S}'\nEOF\nruby /tmp/a.rb",
    f"T='rm {S}'; bash -c \"$T\"",
    f"echo 'rm {S}' | bash",
    f"cat > /tmp/notes.md <<'EOF'\nrm {S}\nEOF\npython3 a.py 'b",
])
def test_a_text_that_a_program_may_run_is_searched(command: str) -> None:
    assert written_files.written_scope_paths(command, ROOT, ROOT) == [S]
