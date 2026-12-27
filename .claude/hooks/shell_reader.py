import re
from collections.abc import Iterable, Iterator, Sequence

SEPARATORS = {";", "&&", "||", "|", "&", "(", ")", "|&", ";;", ";&", ";;&"}
REDIRECTS = {">", ">>", "&>", "&>>", ">|", "<>"}
INPUTS = {"<", "<<", "<<-", "<<<"}
HEREDOCS = {"<<", "<<-"}
COPIES = {">&": ">", "<&": "<"}
OPERATORS = sorted(SEPARATORS | REDIRECTS | INPUTS | set(COPIES), key=len, reverse=True)
KEYWORDS = {"{", "}", "!", "if", "then", "else", "elif", "do", "while", "until"}
PROCESS_OPENERS = ("<(", ">(")
PROCESS_FILE = "/dev/fd/63"
OUTPUT = "$()"
QUOTES = ("'", '"')
DOLLAR_QUOTES = ("$'", '$"')
WORD_ENDS = " \t\r\n;&|()<>"
COPIED_STREAM = re.compile(r"[ \t]*(?:\d+-?|-)(?=[\s;&|()<>]|$)")
STREAM_NUMBER = re.compile(r"\d+(?=[<>](?!\())")
VARIABLE = re.compile(r"\$([A-Za-z_]\w*)")
ESCAPES = {"n": "\n", "t": "\t", "r": "\r"}


class Token(str):
    nested: Sequence[list[Token]] = ()
    body: str | None = None
    quoted = False
    span = (0, 0)
    body_span = (0, 0)


class Operator(Token):
    pass


class Word(Token):
    pass


class Reader:
    def __init__(self, text: str) -> None:
        self.text = text
        self.at = 0
        self.outer: list[Token] = []

    def ahead(self, count: int = 1) -> str:
        return self.text[self.at:self.at + count]

    def take(self, count: int = 1) -> str:
        taken = self.ahead(count)
        if len(taken) < count:
            raise ValueError("the command ends inside a quote or a nested command")
        self.at += count
        return taken

    def skip_blanks(self) -> None:
        while self.ahead() in (" ", "\t", "\r") or self.ahead(2) == "\\\n":
            self.at += 2 if self.ahead() == "\\" else 1

    def skip_comment(self) -> None:
        end = self.text.find("\n", self.at)
        self.at = len(self.text) if end < 0 else end

    def tokens(self, inner: bool = False) -> list[Token]:
        tokens: list[Token] = [] if inner else self.outer
        groups: list[str] = []
        waiting: list[tuple[Token, bool, bool]] = []
        while True:
            self.skip_blanks()
            char = self.ahead()
            if not char:
                if inner:
                    raise ValueError("the command ends inside a nested command")
                self.read_bodies(waiting, inner)
                return tokens
            if char == "\n":
                self.at += 1
                tokens.append(Operator(";"))
                self.read_bodies(waiting, inner)
                waiting = []
            elif char == "#":
                self.skip_comment()
            elif char == ")" and inner and not groups:
                self.at += 1
                if waiting:
                    raise ValueError("a nested command ends before its heredoc")
                return tokens
            else:
                count, start = len(tokens), self.at
                self.read_token(tokens, groups, waiting)
                for token in tokens[count:]:
                    token.span = (start, self.at)

    def read_token(
        self, tokens: list[Token], groups: list[str], waiting: list[tuple[Token, bool, bool]]
    ) -> None:
        number = STREAM_NUMBER.match(self.text, self.at)
        if number:
            self.at = number.end()
        nested: list[list[Token]] = []
        if self.ahead(2) == "((" and self.arithmetic(nested, 2):
            tokens.append(Word("(("))
            tokens[-1].nested = nested
            return
        operator = self.operator()
        if operator is None:
            word = self.word()
            follow_case(word, tokens, groups)
            tokens.append(word)
        elif operator in COPIES:
            copied = COPIED_STREAM.match(self.text, self.at)
            if copied:
                self.at = copied.end()
            else:
                tokens.append(Operator(COPIES[operator]))
        elif operator in HEREDOCS:
            self.skip_blanks()
            start = self.at
            word = self.word()
            expanded = not set("'\"\\") & set(self.text[start:self.at])
            waiting.append((word, expanded, operator == "<<-"))
            tokens += [Operator(operator), word]
        else:
            tokens.append(Operator(follow_group(operator, groups)))

    def operator(self) -> str | None:
        if self.ahead(2) in PROCESS_OPENERS:
            return None
        found = next(
            (operator for operator in OPERATORS if self.text.startswith(operator, self.at)), None
        )
        self.at += len(found or "")
        return found

    def read_bodies(self, waiting: Iterable[tuple[Token, bool, bool]], inner: bool) -> None:
        ended = True
        for word, expanded, indented in waiting:
            lines, start = [], self.at
            while self.ahead():
                end = self.text.find("\n", self.at)
                end = len(self.text) if end < 0 else end
                line = self.text[self.at:end]
                shown = line.lstrip("\t") if indented else line
                if inner and shown.startswith(word + ")"):
                    self.at = end - len(shown) + len(word)
                    break
                self.at = min(end + 1, len(self.text))
                if shown == word:
                    break
                lines.append(line + "\n")
            else:
                ended = False
            word.body, word.body_span = "".join(lines), (start, self.at)
            if expanded:
                nested = list(word.nested)
                Reader(word.body).expansions(nested)
                word.nested = nested
        if not ended:
            raise ValueError("a heredoc never ends")

    def expansions(self, nested: list[list[Token]]) -> None:
        while self.ahead():
            if self.ahead() in ("$", "`"):
                self.expansion(nested, True)
            else:
                self.at += 2 if self.ahead() == "\\" else 1

    def word(self) -> Word:
        parts: list[str] = []
        nested: list[list[Token]] = []
        quoted = False
        while self.ahead():
            char, pair = self.ahead(), self.ahead(2)
            quoted = quoted or char in QUOTES or pair in DOLLAR_QUOTES
            if pair in PROCESS_OPENERS:
                self.at += 2
                nested.append(self.tokens(inner=True))
                parts.append(PROCESS_FILE)
            elif char in WORD_ENDS:
                break
            elif char == "\\":
                escaped = self.take(2)[1]
                parts.append("" if escaped == "\n" else escaped)
            elif char == "'":
                self.at += 1
                parts.append(self.single_quoted())
            elif pair == "$'":
                self.at += 2
                parts.append(self.escaped_quoted())
            elif char == '"' or pair == '$"':
                self.at += len(pair) if char == "$" else 1
                parts.append(self.double_quoted(nested))
            elif char in "$`":
                parts.append(self.expansion(nested, False))
            else:
                parts.append(self.take())
        word = Word("".join(parts))
        word.nested = nested
        word.quoted = quoted
        return word

    def single_quoted(self) -> str:
        end = self.text.find("'", self.at)
        if end < 0:
            raise ValueError("a single quote never closes")
        quoted = self.text[self.at:end]
        self.at = end + 1
        return quoted

    def escaped_quoted(self) -> str:
        parts: list[str] = []
        while True:
            char = self.take()
            if char == "'":
                return "".join(parts)
            if char == "\\":
                char = self.take()
                char = ESCAPES.get(char, char)
            parts.append(char)

    def double_quoted(self, nested: list[list[Token]]) -> str:
        parts: list[str] = []
        while True:
            char = self.ahead()
            if char and char in "$`":
                parts.append(self.expansion(nested, True))
                continue
            self.take()
            if char == '"':
                return "".join(parts)
            if char == "\\":
                after = self.take()
                char = "" if after == "\n" else after if after in '$`"\\' else char + after
            parts.append(char)

    def expansion(self, nested: list[list[Token]], quoted: bool) -> str:
        start = self.at
        if self.ahead() == "`":
            nested.append(Reader(self.backquoted(quoted)).tokens())
            return OUTPUT
        if self.ahead(3) == "$((" and self.arithmetic(nested, 3):
            return OUTPUT
        if self.ahead(2) == "$(":
            self.at += 2
            nested.append(self.tokens(inner=True))
            return OUTPUT
        if self.ahead(2) == "${":
            self.at += 2
            self.braced(nested, quoted)
            return self.text[start:self.at]
        named = VARIABLE.match(self.text, self.at)
        if named:
            self.at = named.end()
            return f"${{{named.group(1)}}}"
        return self.take()

    def backquoted(self, quoted: bool) -> str:
        self.at += 1
        parts: list[str] = []
        while True:
            char = self.take()
            if char == "`":
                return "".join(parts)
            if char == "\\":
                after = self.take()
                char = after if after in ("$`\\\"" if quoted else "$`\\") else char + after
            parts.append(char)

    def arithmetic(self, nested: list[list[Token]], opener: int) -> bool:
        start = self.at
        found: list[list[Token]] = []
        self.at += opener
        try:
            closed = self.arithmetic_closes(found)
        except ValueError:
            closed = False
        if closed:
            nested += found
        else:
            self.at = start
        return closed

    def arithmetic_closes(self, found: list[list[Token]]) -> bool:
        depth = 0
        while True:
            char = self.ahead()
            if char and char in "$`":
                self.expansion(found, True)
                continue
            if char == ")" and not depth:
                return self.take(2) == "))"
            depth += {"(": 1, ")": -1}.get(char, 0)
            self.take(2 if char == "\\" else 1)
            if char == '"':
                self.double_quoted(found)
            elif char == "'":
                self.single_quoted()

    def braced(self, nested: list[list[Token]], quoted: bool) -> None:
        if self.ahead() in (" ", "\t", "\n", "|"):
            raise ValueError("a nested command stands in braces")
        while True:
            char = self.ahead()
            if char and char in "$`":
                self.expansion(nested, quoted)
                continue
            self.take()
            if char == "}":
                return
            if char == "\\":
                self.take()
            elif char == '"':
                self.double_quoted(nested)
            elif char == "'" and not quoted:
                self.single_quoted()


def starts_command(tokens: Sequence[Token]) -> bool:
    return not tokens or tokens[-1] in (
        SEPARATORS if isinstance(tokens[-1], Operator) else KEYWORDS
    )


def follow_case(word: str, tokens: Sequence[Token], groups: list[str]) -> None:
    if not starts_command(tokens):
        return
    if word == "case":
        groups.append("case")
    elif word == "esac" and groups[-1:] == ["case"]:
        groups.pop()


def follow_group(operator: str, groups: list[str]) -> str:
    if operator == "(":
        groups.append("(")
    elif operator == ")" and groups[-1:] == ["case"]:
        return ";"
    elif operator == ")" and groups:
        groups.pop()
    return operator


def read(command: str) -> list[Token]:
    return Reader(command).tokens()


def attempt(command: str) -> tuple[list[Token], str]:
    reader = Reader(command)
    try:
        reader.tokens()
    except ValueError as error:
        return reader.outer, str(error)
    return reader.outer, ""


def items(tokens: Iterable[Token]) -> Iterator[Token | list[Token]]:
    current: list[Token] = []
    for token in tokens:
        if isinstance(token, Operator) and token in SEPARATORS:
            yield current
            yield token
            current = []
        else:
            current.append(token)
    yield current


def split_redirects(
    tokens: Iterable[Token],
) -> tuple[list[Token], list[Token], list[tuple[Token, Token]]]:
    args: list[Token] = []
    targets: list[Token] = []
    inputs: list[tuple[Token, Token]] = []
    stream = iter(tokens)
    for token in stream:
        if not isinstance(token, Operator):
            args.append(token)
        elif token in REDIRECTS:
            targets.append(next(stream, Word()))
        else:
            inputs.append((token, next(stream, Word())))
    return args, targets, inputs
