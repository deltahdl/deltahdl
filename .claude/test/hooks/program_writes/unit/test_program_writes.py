from collections.abc import Sequence

import pytest

import program_writes
from program_writes import COVERED, REMOVED, WRITTEN, Target
from shell_reader import Token
from source_reach import ANY

Found = list[tuple[str, str, Sequence[str]]]


def found(command: str) -> Found:
    name, *words = command.split()
    targets = program_writes.targets(name, [Token(word) for word in words])
    return [(target.path, target.kind, list(target.sources)) for target in targets]


def written(*paths: str) -> Found:
    return [(path, WRITTEN, []) for path in paths]


def covered(*paths: str) -> Found:
    return [(path, COVERED, []) for path in paths]


def filled(folder: str, *sources: str) -> Found:
    return [(folder, WRITTEN, list(sources))]


@pytest.mark.parametrize(("command", "expected"), [
    ("tee -a a b", [("a", WRITTEN, []), ("b", WRITTEN, [])]),
    ("unlink a", [("a", WRITTEN, [])]),
    ("rm -rf a b", [("a", REMOVED, []), ("b", REMOVED, [])]),
    ("cp", []),
    ("cp a", []),
    ("cp a b", [("b", WRITTEN, ["a"])]),
    ("cp -r a/ b c", [("c", WRITTEN, ["a/", "b"])]),
    ("cp -t c a b", [("c", WRITTEN, ["a", "b"])]),
    ("mv", []),
    ("mv a", []),
    ("mv a/ b", [("a/", REMOVED, []), ("b", WRITTEN, ["a"])]),
    ("mv -t c a", [("a", REMOVED, []), ("c", WRITTEN, ["a"])]),
])
def test_each_program_names_what_it_writes_removes_and_puts_there(
    command: str, expected: Found
) -> None:
    assert found(command) == expected


@pytest.mark.parametrize(("source", "expected"), [
    ("a", ["to/a"]),
    ("/x/a", ["to/a"]),
    ("a/", [f"to/{ANY}"]),
    ("a/.", [f"to/{ANY}"]),
    ("..", [f"to/{ANY}"]),
    ("a/*", ["to/*"]),
    ("a/{b,c}", ["to/b", "to/c"]),
    ("{a/b,c}", ["to/b", "to/c"]),
    ("", []),
])
def test_a_source_lands_under_its_own_last_name(source: str, expected: list[str]) -> None:
    assert program_writes.landed("to", [source]) == expected


@pytest.mark.parametrize(("kind", "text", "expected"), [
    (COVERED, ".", True),
    (COVERED, "a", True),
    (REMOVED, "a", True),
    (REMOVED, "a/", True),
    (REMOVED, ".", False),
    (REMOVED, "a/..", False),
    (REMOVED, "../", False),
    (WRITTEN, "a", False),
])
def test_what_a_target_takes_with_it(kind: str, text: str, expected: bool) -> None:
    assert Target("$D", kind).whole(text) is expected


@pytest.mark.parametrize(("command", "expected"), [
    ("touch a b", written("a", "b")),
    ("touch -r x -d now -t 1 -A 1 a", written("a")),
    ("touch --reference x --date=now a", written("a")),
    ("truncate -s 0 a", written("a")),
    ("truncate --size 0 -r x a", written("a")),
    ("ed -s a", written("a")),
    ("ed -p x a", written("a")),
    ("ex -s a", written("a")),
    ("vim +3 -c x a", written("a")),
    ("vi a b", written("a", "b")),
    ("nvim a", written("a")),
    ("gzip a", written("a")),
    ("gunzip -k -S .x a.gz", written("a.gz")),
    ("gzip -c a", []),
    ("gunzip --list a", []),
    ("dd if=a of=b bs=1", written("b")),
    ("dd if=a", []),
    ("sort -u a", []),
    ("sort -o a b", written("a")),
    ("sort -uoa b", written("a")),
    ("sort --output=a -t x -k 1 b", written("a")),
    ("sort b --out a", written("a")),
    ("split a", written("xaa")),
    ("split -l 1 a b/c", written("b/caa")),
    ("split -b 1 - b/", written("b/aa")),
    ("curl u", []),
    ("curl -o a u", written("a")),
    ("curl -sSLoa -H x u", written("a")),
    ("curl --output a u --output b v", written("a", "b")),
    ("curl --output-dir d -o a u", written("d/a")),
    ("curl -O https://h/p/a?b=c", written("a")),
    ("curl --remote-name --output-dir d https://h/a", written("d/a")),
    ("curl -O https://h/", []),
])
def test_a_program_names_the_files_it_writes(command: str, expected: Found) -> None:
    assert found(command) == expected


@pytest.mark.parametrize(("command", "expected"), [
    ("ln -s a/b", filled(".", "a/b")),
    ("ln -sf a b", filled("b", "a")),
    ("ln -st d a", filled("d", "a")),
    ("install a b", filled("b", "a")),
    ("install -m 644 -o x -g y a b", filled("b", "a")),
    ("install --target-directory=d a", filled("d", "a")),
    ("install -d a b", []),
    ("install --directory a", []),
    ("ditto", []),
    ("ditto a", []),
    ("ditto a b", filled("b", "a/")),
    ("ditto --arch x a b c", filled("c", "a/", "b/")),
    ("ditto -ck a b", filled("b")),
    ("ditto -xk a b", filled("b", "a/")),
])
def test_a_program_names_the_folder_it_fills_and_from_what(command: str, expected: Found) -> None:
    assert found(command) == expected


@pytest.mark.parametrize(("command", "expected"), [
    ("rsync a", []),
    ("rsync -a a/ b", filled("b", "a/")),
    ("rsync -a a b c", filled("c", "a", "b")),
    ("rsync -a a b --exclude x", filled("b", "a")),
    ("rsync -e ssh h:a b", filled("b", "h:a")),
    ("rsync -an a b", []),
    ("rsync --dry-run a b", []),
    ("rsync --list-only a b", []),
    ("rsync -a a h:b", []),
    ("rsync -a a u@h:b", []),
    ("rsync -a a rsync://h/b", []),
    ("rsync -a a b/c:d", filled("b/c:d", "a")),
    ("rsync -a --delete a/ b", [("b", COVERED, ["a/"])]),
    ("rsync -a --delete-excluded a/ b", [("b", COVERED, ["a/"])]),
    ("rsync -R a/b c", filled("c", "a/b/")),
    ("rsync --files-from x a b", filled("b", "a/")),
    ("rsync --remove-source-files a b", [*covered("a"), *filled("b", "a")]),
    ("rsync --remove-source-files a h:b", covered("a")),
])
def test_rsync_names_what_it_fills_clears_and_takes_away(command: str, expected: Found) -> None:
    assert found(command) == expected


@pytest.mark.parametrize(("command", "expected"), [
    ("tar", []),
    ("tar tf a", []),
    ("tar -tzf a", []),
    ("tar xf a", filled(".", ANY)),
    ("tar xzf a -C d", filled("d", ANY)),
    ("tar xfC a d", filled("d", ANY)),
    ("tar -x -C d", filled("d", ANY)),
    ("tar -C d -C e -xf a", filled("d/e", ANY)),
    ("tar --extract --file a --directory=d", filled("d", ANY)),
    ("gtar -xf a", filled(".", ANY)),
    ("bsdtar -xf a", filled(".", ANY)),
    ("tar -xf a b c/d", covered("b", "c/d")),
    ("tar -xf a -C d b", covered("d/b")),
    ("tar -xf a --exclude x b", covered("b")),
    ("tar -xf a --strip-components 1 b", filled(".", ANY)),
    ("tar -xOf a b", []),
    ("tar -xf a --to-stdout", []),
    ("tar -czf a b", written("a")),
    ("tar -C d -cf - b", written("-")),
    ("tar -c b", []),
    ("tar --remove-files -cf a b", [*written("a"), *covered("b")]),
    ("unzip", []),
    ("unzip a", filled(".", ANY)),
    ("unzip -qo a -d b", filled("b", ANY)),
    ("unzip -oP x a -db", filled("b", ANY)),
    ("unzip a b c", covered("b", "c")),
    ("unzip a b -d d", covered("d/b")),
    ("unzip a -x b", filled(".", ANY)),
    ("unzip -j a b", filled(".", ANY)),
    ("unzip -l a", []),
    ("unzip -p a b", []),
])
def test_an_archive_names_what_it_may_unpack(command: str, expected: Found) -> None:
    assert found(command) == expected


@pytest.mark.parametrize(("command", "expected"), [
    ("perl -pi -e x a b", written("a", "b")),
    ("perl -i.bak -pe x a", written("a")),
    ("perl -i -E x a", written("a")),
    ("perl -i a b", written("b")),
    ("perl -Mstrict -pi -e x a", written("a")),
    ("perl -ne x a", []),
    ("ruby -pi -e x a", written("a")),
    ("gawk -i inplace x a", written("a")),
    ("gawk -i inplace -f x a", written("a")),
    ("gawk --include inplace x a", written("a")),
    ("gawk -i other x a", []),
    ("awk x a", []),
])
def test_a_one_line_program_names_the_files_it_edits_in_place(
    command: str, expected: Found
) -> None:
    assert found(command) == expected
