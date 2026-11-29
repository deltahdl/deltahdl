from lib.python.run_tests_common import BINARY


def marker(event: str, case: str) -> str:
    return (
        f'100 write(-1, "deltahdl-case-{event} {case}\\n", 40)'
        " = -1 EBADF (Bad file descriptor)\n"
    )


def outside(name: str, args: str) -> str:
    return f"100 {name}({args}) = 3\n"


def ran(case: str) -> str:
    return f'100 write(1, "[ RUN      ] {case}\\n", 30) = 30\n'


def case_lines(case: str, *inside: str) -> list[str]:
    return [ran(case), marker("start", case), *inside, marker("end", case)]


OPEN_A_FILE = outside("openat", 'AT_FDCWD, "data.txt", O_RDONLY')


def start_deltahdl(environment: str) -> str:
    return outside(
        "execve", f'"{BINARY}", ["{BINARY}", "a.sv"], [{environment}]',
    )


START_DELTAHDL = start_deltahdl('"HOME=/h"')
