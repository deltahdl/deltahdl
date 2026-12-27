from pathlib import Path

import pytest

import written_files

ROOT = Path("/work/repository")
S = "src/main.cpp"
ALL = ["src", "lib/cpp", "test/src"]


def written(command: str, folder: str = ".") -> list[str]:
    return written_files.written_scope_paths(command, ROOT / folder, ROOT)


@pytest.mark.parametrize(("command", "expected"), [
    ("touch src/added.cpp", ["src/added.cpp"]),
    (f"truncate -s 0 {S}", [S]),
    (f"ln -sf /tmp/a {S}", [S]),
    ("ln -s /tmp/src", ["src"]),
    (f"install /tmp/a {S}", [S]),
    ("install /tmp/a src", ["src"]),
    ("ditto /tmp/new src", ["src"]),
    ("ditto /tmp/new .", ALL),
    ("rsync -a /tmp/new/ src/", ["src"]),
    ("rsync -a /tmp/new/ .", ALL),
    ("rsync -a /tmp/new/src .", ["src"]),
    ("rsync -a --delete /tmp/docs .", ALL),
    ("rsync -a --remove-source-files src/ /tmp/x", ["src"]),
    (f"dd if=/tmp/a of={S}", [S]),
    (f"D={S}; dd if=/tmp/a of=$D", [S]),
    (f"sort -o {S} /tmp/a", [S]),
    ("split -l 1 /tmp/a src/part", ["src/partaa"]),
    ("cd src && split -l 1 /tmp/a", ["src/xaa"]),
    (f"curl -o {S} https://h/a", [S]),
    ("cd src && curl -O https://h/a.cpp", ["src/a.cpp"]),
    ("tar -xf /tmp/a.tar -C src", ["src"]),
    ("tar -xf /tmp/a.tar", ALL),
    ("git -C /tmp/x archive HEAD | tar -x", ALL),
    ("tar -xf /tmp/a.tar src", ["src"]),
    ("tar -xf /tmp/a.tar ./", ALL),
    ("tar -cf src/a.tar docs", ["src/a.tar"]),
    ("unzip -o /tmp/a.zip", ALL),
    ("unzip -o /tmp/a.zip -d src", ["src"]),
    (f"ed {S} < /tmp/a", [S]),
    (f"ex -s {S}", [S]),
    (f"vim {S}", [S]),
    (f"gzip {S}", [S]),
])
def test_each_program_that_writes_a_source_file_names_it(
    command: str, expected: list[str]
) -> None:
    assert written(command) == expected


@pytest.mark.parametrize("command", [
    "touch /tmp/stamp docs/a",
    f"touch -r {S} /tmp/stamp",
    f"ln -s ../../{S} docs/a",
    f"install {S} /tmp/a",
    "install -d docs/new",
    "ditto src /tmp/copy",
    "rsync -a src/ /tmp/copy/",
    "rsync -an /tmp/new/ src/",
    "rsync -a src/ host:src/",
    "rsync -a /tmp/new/docs .",
    f"dd if={S} of=/tmp/a",
    f"sort {S}",
    f"sort -o /tmp/a {S}",
    f"split -l 1 {S} /tmp/part",
    f"split -l 1 {S} t",
    f"curl -T {S} https://h/a",
    "curl -o /tmp/a https://h/src/a.cpp",
    "tar -cf /tmp/a.tar src",
    "tar -tf /tmp/a.tar src",
    "tar -xf /tmp/a.tar -C /tmp/x",
    "tar -xf /tmp/a.tar -C docs",
    "tar -xf /tmp/a.tar docs",
    "tar -xOf /tmp/a.tar src",
    "unzip -l /tmp/a.zip src",
    "unzip /tmp/a.zip -d /tmp/x",
    "unzip /tmp/a.zip docs/a",
    f"gzip -c {S} > /tmp/a.gz",
])
def test_each_program_goes_through_where_it_only_reads_a_source_file(command: str) -> None:
    assert written(command) == []
