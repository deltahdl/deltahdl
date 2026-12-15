#pragma once

#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "fixture_recorded_run.h"
#include "helpers_diagnostic_view.h"
#include "lexer/lexer.h"
#include "parser/ast_design.h"
#include "parser/parser.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

struct ParseResult : RecordedRun {
  Arena arena;
  CompilationUnit* cu = nullptr;
};

inline const Diagnostic* FindDiag(const ParseResult& result,
                                  std::string_view needle) {
  return FindMessage(result.diags, needle);
}

inline ParseResult Parse(const std::string& src) {
  ParseResult result;
  auto fid = result.mgr.AddFile("<test>", src);
  DiagEngine diag(result.mgr);
  Lexer lexer(result.mgr.FileContent(fid), fid, diag);
  Parser parser(lexer, result.arena, diag);
  result.cu = parser.Parse();
  RecordDiagnostics(diag, result);
  return result;
}

[[nodiscard]] inline bool ParseOk(const std::string& src) {
  return !Parse(src).has_errors;
}

inline ParseResult ParseLibrary(const std::string& src) {
  ParseResult result;
  auto fid = result.mgr.AddFile("<test>", src);
  DiagEngine diag(result.mgr);
  Lexer lexer(result.mgr.FileContent(fid), fid, diag);
  Parser parser(lexer, result.arena, diag);
  result.cu = parser.ParseLibraryText();
  RecordDiagnostics(diag, result);
  return result;
}

inline ParseResult ParseWithPreprocessor(const std::string& src) {
  ParseResult result;
  DiagEngine diag(result.mgr);
  auto fid = result.mgr.AddFile("<test>", src);
  Preprocessor preproc(result.mgr, diag, {});
  auto pp = preproc.Preprocess(fid);
  auto pp_fid = result.mgr.AddPreprocessedFile("<preprocessed>", pp,
                                               preproc.LineOrigins());
  Lexer lexer(result.mgr.FileContent(pp_fid), pp_fid, diag,
              TextOrigin::kPreprocessorOutput);
  Parser parser(lexer, result.arena, diag);
  result.cu = parser.Parse();
  result.cu->default_nettype = preproc.DefaultNetType();
  result.cu->unconnected_drive = preproc.UnconnectedDrive();
  for (auto* mod : result.cu->modules) {
    for (const auto& cell_name : preproc.CellModuleNames()) {
      if (mod->name == cell_name) {
        mod->is_cell = true;
        break;
      }
    }
  }
  result.cu->default_decay_time = preproc.DefaultDecayTime();
  result.cu->default_decay_time_real = preproc.DefaultDecayTimeReal();
  result.cu->default_decay_time_infinite = preproc.DefaultDecayTimeInfinite();
  result.cu->default_trireg_strength = preproc.DefaultTriregStrength();
  result.cu->has_default_trireg_strength = preproc.HasDefaultTriregStrength();
  result.cu->delay_mode_directive = preproc.DelayModeDirective();
  RecordDiagnostics(diag, result);
  return result;
}

[[nodiscard]] inline bool ParseWithPreprocessorOk(const std::string& src) {
  return !ParseWithPreprocessor(src).has_errors;
}
