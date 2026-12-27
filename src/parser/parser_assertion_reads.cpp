#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string_view>
#include <vector>

#include "common/source_loc.h"
#include "common/system_functions.h"
#include "lexer/lexer.h"
#include "lexer/token.h"
#include "parser/ast_module.h"
#include "parser/parser.h"
#include "parser/parser_property_spec_internal.h"

namespace delta {

namespace {

struct OpenInstance {
  std::string_view callee;
  int depth = 0;
  size_t index = 0;
  size_t tokens = 0;
  Token first;
};

struct AssertionTextScan {
  ModuleItem* item = nullptr;
  Token prev;
  Token prev2;
  int parens = 0;
  int brackets = 0;
  int const_bracket = 0;
  std::vector<OpenInstance> open;
  int braces = 0;
  std::vector<int> patterns;
  bool in_attribute = false;
  int specialization = 0;
  int type_operand = 0;

  void CountArgToken(const Token& t) {
    if (open.empty() || parens < open.back().depth) return;
    OpenInstance& inst = open.back();
    if (inst.tokens++ == 0) inst.first = t;
  }

  void FinishArg() {
    OpenInstance& inst = open.back();
    if (inst.tokens == 1 && inst.first.Is(TokenKind::kIdentifier)) {
      item->assertion_instance_args.push_back(
          {inst.callee, inst.index, inst.first.text, inst.first.loc});
    }
    ++inst.index;
    inst.tokens = 0;
  }

  bool OpensConstBracket(const Token& next) const {
    return prev.Is(TokenKind::kHashHash) || next.Is(TokenKind::kStar) ||
           next.Is(TokenKind::kEq) || next.Is(TokenKind::kArrow) ||
           next.Is(TokenKind::kPlus);
  }

  bool IsPatternKey(const Token& next) const {
    return !patterns.empty() && next.Is(TokenKind::kColon) &&
           (prev.Is(TokenKind::kApostropheLBrace) ||
            prev.Is(TokenKind::kComma));
  }

  bool OpensATypeOperand() const {
    return prev.Is(TokenKind::kLParen) &&
           (prev2.Is(TokenKind::kKwType) || TakesADataType(prev2.text));
  }

  void Brace(const Token& t) {
    if (t.Is(TokenKind::kRBrace)) {
      if (!patterns.empty() && patterns.back() == braces) patterns.pop_back();
      --braces;
      return;
    }
    ++braces;
    if (t.Is(TokenKind::kApostropheLBrace)) patterns.push_back(braces);
  }

  void Identifier(const Token& t, const Token& next) {
    if (prev.Is(TokenKind::kDot) || prev.Is(TokenKind::kColonColon) ||
        IsPatternKey(next) || type_operand > 0) {
      return;
    }
    if (prev.Is(TokenKind::kHashHash)) {
      item->assertion_const_names.push_back(t.text);
      item->assertion_reads.push_back({t.text, t.loc});
      return;
    }
    if (prev.Is(TokenKind::kIdentifier) && !prev2.Is(TokenKind::kDot) &&
        !prev2.Is(TokenKind::kColonColon) && !prev2.Is(TokenKind::kHashHash)) {
      item->assertion_local_names.push_back(t.text);
      return;
    }
    if (next.Is(TokenKind::kIdentifier) || next.Is(TokenKind::kColonColon) ||
        next.Is(TokenKind::kLParen) || next.Is(TokenKind::kApostrophe)) {
      return;
    }
    if (const_bracket > 0) {
      item->assertion_const_names.push_back(t.text);
    }
    item->assertion_reads.push_back(
        {t.text, t.loc, next.Is(TokenKind::kDot), OpensATypeOperand()});
  }

  void OpenParen(const Token& t) {
    CountArgToken(t);
    ++parens;
    if (specialization == 0 && prev.Is(TokenKind::kHash))
      specialization = parens;
    if (specialization > 0 && type_operand == 0 && prev.Is(TokenKind::kKwType))
      type_operand = parens;
    if (prev.Is(TokenKind::kIdentifier) && !prev2.Is(TokenKind::kDot) &&
        !prev2.Is(TokenKind::kColonColon)) {
      open.push_back({prev.text, parens, 0, 0, {}});
    }
  }

  void CloseParen(const Token& t) {
    if (AtArgListDepth()) {
      if (open.back().index > 0 || open.back().tokens > 0) FinishArg();
      open.pop_back();
    } else {
      CountArgToken(t);
    }
    if (type_operand == parens) type_operand = 0;
    if (specialization == parens) specialization = 0;
    --parens;
  }

  bool AtArgListDepth() const {
    return !open.empty() && open.back().depth == parens;
  }

  void OtherToken(const Token& t, const Token& next) {
    CountArgToken(t);
    if (t.Is(TokenKind::kLBracket)) {
      ++brackets;
      if (const_bracket == 0 && OpensConstBracket(next)) {
        const_bracket = brackets;
      }
    } else if (t.Is(TokenKind::kRBracket)) {
      if (const_bracket == brackets) const_bracket = 0;
      --brackets;
    } else if (t.Is(TokenKind::kIdentifier)) {
      Identifier(t, next);
    } else if (t.Is(TokenKind::kApostropheLBrace) || t.Is(TokenKind::kLBrace) ||
               t.Is(TokenKind::kRBrace)) {
      Brace(t);
    }
  }

  void Step(const Token& t, const Token& next) {
    if (in_attribute || t.Is(TokenKind::kAttrStart)) {
      in_attribute = !t.Is(TokenKind::kAttrEnd);
      return;
    }
    if (t.Is(TokenKind::kLParen)) {
      OpenParen(t);
    } else if (t.Is(TokenKind::kRParen)) {
      CloseParen(t);
    } else if (t.Is(TokenKind::kComma) && AtArgListDepth()) {
      FinishArg();
    } else {
      OtherToken(t, next);
    }
    prev2 = prev;
    prev = t;
  }
};

enum class BraceKind : uint8_t { kList, kConcat, kElements, kPattern };

struct BraceFrame {
  BraceKind kind = BraceKind::kList;
  int parens = 0;
  std::size_t item_tokens = 0;
  Token first;
};

bool IsUnsizedNumber(const Token& t) {
  const std::size_t kTick = t.text.find('\'');
  return t.Is(TokenKind::kIntLiteral) &&
         (kTick == std::string_view::npos || kTick == 0);
}

class ConcatItemScan {
 public:
  explicit ConcatItemScan(std::vector<SourceLoc>* found) : found_(found) {}

  void Step(const Token& t) {
    if (t.Is(TokenKind::kLParen)) {
      ++parens_;
    } else if (t.Is(TokenKind::kRParen)) {
      --parens_;
    } else if (t.Is(TokenKind::kLBrace) || t.Is(TokenKind::kApostropheLBrace)) {
      Open(t);
    } else if (t.Is(TokenKind::kRBrace)) {
      Close();
    } else if (t.Is(TokenKind::kComma) && AtTopDepth()) {
      EndItem();
    } else {
      Count(t);
    }
    prev2_ = prev_;
    prev_ = t;
  }

 private:
  bool AtTopDepth() const { return frames_.back().parens == parens_; }

  void Count(const Token& t) {
    BraceFrame& top = frames_.back();
    if (top.item_tokens == 0) top.first = t;
    ++top.item_tokens;
  }

  void EndItem() {
    BraceFrame& top = frames_.back();
    if (top.kind == BraceKind::kConcat && top.item_tokens == 1 &&
        IsUnsizedNumber(top.first)) {
      found_->push_back(top.first.loc);
    }
    top.item_tokens = 0;
  }

  BraceKind KindOpenedBy(const Token& t) const {
    if (t.Is(TokenKind::kApostropheLBrace)) return BraceKind::kPattern;
    if (prev_.Is(TokenKind::kKwInside) || prev_.Is(TokenKind::kKwDist))
      return BraceKind::kList;
    const bool kInPattern =
        AtTopDepth() && frames_.back().kind == BraceKind::kPattern;
    if (kInPattern &&
        (!prev_.Is(TokenKind::kColon) || !prev2_.Is(TokenKind::kKwDefault)))
      return BraceKind::kElements;
    return BraceKind::kConcat;
  }

  void Open(const Token& t) {
    const BraceKind kKind = KindOpenedBy(t);
    Count(t);
    frames_.push_back(
        {.kind = kKind, .parens = parens_, .item_tokens = 0, .first = Token()});
  }

  void Close() {
    EndItem();
    frames_.resize(std::max<std::size_t>(frames_.size(), 2) - 1);
  }

  std::vector<SourceLoc>* found_;
  std::vector<BraceFrame> frames_ = {BraceFrame()};
  int parens_ = 0;
  Token prev_;
  Token prev2_;
};

}  // namespace

void ParserPropertySpecHelpers::RecordAssertionReads(Parser& p,
                                                     ModuleItem* item,
                                                     TokenKind end) {
  auto saved = p.lexer_.SavePos();
  AssertionTextScan scan;
  scan.item = item;
  ConcatItemScan concat(&item->unsized_concat_items);
  while (true) {
    Token t = p.lexer_.Peek();
    if (t.IsEof()) break;
    if (t.Is(end) && (end != TokenKind::kRParen || scan.parens == 0)) break;
    p.lexer_.Next();
    scan.Step(t, p.lexer_.Peek());
    concat.Step(t);
  }
  p.lexer_.RestorePos(saved);
}

}  // namespace delta
