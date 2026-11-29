import posixpath
import re
from collections.abc import Iterable

FILE_SYSTEM_FUNCTIONS = (
    "::access", "::chdir", "::chmod", "::creat", "::faccessat", "::fchmodat",
    "::fopen", "::freopen", "::fstatat", "::link", "::linkat", "::lstat",
    "::mkdir", "::mkdirat", "::mkdtemp", "::mkostemp", "::mkstemp", "::open",
    "::openat", "::opendir", "::readlink", "::readlinkat", "::realpath",
    "::remove", "::rename", "::renameat", "::rmdir", "::scandir", "::stat",
    "::symlink", "::symlinkat", "::tmpfile", "::truncate", "::unlink",
    "::unlinkat",
    "::std::filesystem::canonical", "::std::filesystem::copy",
    "::std::filesystem::copy_file", "::std::filesystem::copy_symlink",
    "::std::filesystem::create_directories",
    "::std::filesystem::create_directory",
    "::std::filesystem::create_directory_symlink",
    "::std::filesystem::create_hard_link", "::std::filesystem::create_symlink",
    "::std::filesystem::equivalent", "::std::filesystem::exists",
    "::std::filesystem::file_size", "::std::filesystem::hard_link_count",
    "::std::filesystem::is_block_file", "::std::filesystem::is_character_file",
    "::std::filesystem::is_directory", "::std::filesystem::is_empty",
    "::std::filesystem::is_fifo", "::std::filesystem::is_other",
    "::std::filesystem::is_regular_file", "::std::filesystem::is_socket",
    "::std::filesystem::is_symlink", "::std::filesystem::last_write_time",
    "::std::filesystem::permissions", "::std::filesystem::proximate",
    "::std::filesystem::read_symlink", "::std::filesystem::relative",
    "::std::filesystem::remove", "::std::filesystem::remove_all",
    "::std::filesystem::rename", "::std::filesystem::resize_file",
    "::std::filesystem::space", "::std::filesystem::status",
    "::std::filesystem::symlink_status",
    "::std::filesystem::temp_directory_path",
    "::std::filesystem::weakly_canonical",
)
PROGRAM_FUNCTIONS = (
    "::execl", "::execle", "::execlp", "::execv", "::execve", "::execvp",
    "::execvpe", "::fexecve", "::popen", "::posix_spawn", "::posix_spawnp",
    "::system",
)
LIBRARY_FUNCTIONS = ("::dlmopen", "::dlopen")
SOCKET_FUNCTIONS = ("::bind", "::connect", "::socket")
OUTSIDE_FUNCTIONS = (
    FILE_SYSTEM_FUNCTIONS + PROGRAM_FUNCTIONS + LIBRARY_FUNCTIONS
    + SOCKET_FUNCTIONS
)
FILE_STREAMS = (
    "::std::basic_fstream", "::std::basic_ifstream", "::std::basic_ofstream",
)
FILE_BUFFERS = FILE_STREAMS + ("::std::basic_filebuf",)
DIRECTORY_ITERATORS = (
    "::std::filesystem::directory_iterator",
    "::std::filesystem::recursive_directory_iterator",
)
OPENING_CONSTRUCTIONS = FILE_STREAMS + DIRECTORY_ITERATORS
BODY = "body"

_BINDING_RE = re.compile(
    rf'^(?P<path>.+):(?P<line>\d+):(?P<column>\d+): note: "{BODY}" binds here$'
)

Position = tuple[str, int, int]


def _names(names: Iterable[str]) -> str:
    return ", ".join(f'"{name}"' for name in names)


def clang_query() -> str:
    calls = f"callExpr(callee(functionDecl(hasAnyName({_names(OUTSIDE_FUNCTIONS)}))))"
    constructions = (
        "cxxConstructExpr(hasDeclaration(cxxConstructorDecl(ofClass("
        f"hasAnyName({_names(OPENING_CONSTRUCTIONS)})))), "
        "unless(argumentCountIs(0)))"
    )
    opens = (
        'cxxMemberCallExpr(callee(cxxMethodDecl(hasName("open"), '
        f"ofClass(hasAnyName({_names(FILE_BUFFERS)})))))"
    )
    return "\n".join((
        "set output diag",
        "set bind-root false",
        f"match stmt(anyOf({calls}, {constructions}, {opens}), "
        'isExpansionInFileMatching("/src/"), '
        f'forCallable(functionDecl(hasBody(compoundStmt().bind("{BODY}")))))',
    )) + "\n"


def relative_to(root: str, path: str) -> str:
    prefix = root.rstrip("/") + "/"
    path = posixpath.normpath(path)
    return path[len(prefix):] if path.startswith(prefix) else path


def bodies_reaching_outside(root: str, lines: Iterable[str]) -> frozenset[Position]:
    found: set[Position] = set()
    for line in lines:
        match = _BINDING_RE.match(line.rstrip("\n"))
        if match is not None:
            found.add((
                relative_to(root, match.group("path")),
                int(match.group("line")),
                int(match.group("column")),
            ))
    return frozenset(found)
