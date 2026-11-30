#pragma once

#include <vector>

#include "lexer/lexer.h"
#include "lexer/token.h"

using namespace delta;

inline std::vector<Token> LexAll(Lexer& lexer) {
  std::vector<Token> tokens;
  while (true) {
    auto tok = lexer.Next();
    tokens.push_back(tok);
    if (tok.IsEof()) return tokens;
  }
}
