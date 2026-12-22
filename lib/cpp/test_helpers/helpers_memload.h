#pragma once

#include <cstdint>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

#include "common/types.h"
#include "fixture_simulator.h"
#include "parser/ast_expr.h"
#include "simulator/evaluation.h"
#include "simulator/memory_selection.h"
#include "simulator/sim_context.h"
#include "simulator/variable.h"

using namespace delta;

inline void SetupMem(SimFixture& f, const char* name, int lo, int size,
                     uint32_t width) {
  f.ctx.RegisterArray(
      name, {static_cast<uint32_t>(lo), static_cast<uint32_t>(size), width,
             false, false, false, true});
  for (int i = 0; i < size; ++i) {
    std::string nm = std::string(name) + "[" + std::to_string(lo + i) + "]";
    auto* s = f.arena.AllocString(nm.c_str(), nm.size());
    auto* v = f.ctx.CreateVariable(std::string_view(s, nm.size()), width);
    v->value = MakeLogic4VecVal(f.arena, width, 0);
  }
}

inline Variable* Cell(SimFixture& f, const char* name, int addr) {
  std::string nm = std::string(name) + "[" + std::to_string(addr) + "]";
  return f.ctx.FindVariable(nm);
}

inline std::string HexValuesOf(SimFixture& f,
                               const std::vector<std::string>& exprs) {
  std::string out;
  for (const std::string& text : exprs) {
    if (!out.empty()) out += ' ';
    out += FormatArg(EvalExpr(ParseExprFrom(text, f), f.ctx, f.arena), 'h');
  }
  return out;
}

inline bool LoadText(SimFixture& f, const std::string& call,
                     std::string_view text) {
  bool is_selected = false;
  TransferMemory(*ParseExprFrom(call, f), f.ctx, f.arena,
                 [&](const MemoryTask& task, const MemorySelection& selection,
                     const Expr&) {
                   LoadMemory(task, selection, text);
                   is_selected = true;
                 });
  return is_selected;
}

inline std::string DumpedText(SimFixture& f, const std::string& call) {
  std::ostringstream out;
  TransferMemory(
      *ParseExprFrom(call, f), f.ctx, f.arena,
      [&out](const MemoryTask& task, const MemorySelection& selection,
             const Expr&) { DumpMemory(task, selection, out); });
  return out.str();
}
