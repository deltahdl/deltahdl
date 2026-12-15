#include <gtest/gtest.h>

#include <filesystem>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/source_loc.h"
#include "common/source_mgr.h"
#include "elaborator/elaborator.h"
#include "elaborator/rtlir.h"
#include "fixture_diagnosed.h"
#include "fixture_scratch_dir.h"
#include "lexer/lexer.h"
#include "parser/ast_design.h"
#include "parser/library_map.h"
#include "parser/parser.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

namespace {

struct MappedSource {
  std::string name;
  std::string text;
};

struct MappedDesign {
  SourceManager mgr;
  Arena arena;
  GuardedDiagEngine diag{mgr};
  LibraryMap map;
  CompilationUnit* unit = nullptr;
};

bool AssembleMapped(ScratchDir& tmp, MappedDesign& d,
                    const std::vector<MappedSource>& files) {
  auto map_path = tmp.Write("lib.map",
                            "library work t.sv;\n"
                            "library libA a.sv;\n"
                            "library libB b.sv;\n");
  if (!d.map.LoadMapFile(map_path)) return false;
  Preprocessor pp(d.mgr, d.diag, {});
  for (const auto& file : files) {
    auto path = tmp.Write(file.name, file.text).string();
    auto out = pp.Preprocess(d.mgr.AddFile(path, file.text));
    auto fid =
        d.mgr.AddPreprocessedFile("<preprocessed>", out, pp.LineOrigins());
    Lexer lexer(d.mgr.FileContent(fid), fid, d.diag,
                TextOrigin::kPreprocessorOutput);
    Parser parser(lexer, d.arena, d.diag);
    auto* cu = parser.Parse();
    if (cu == nullptr || d.diag.HasErrors()) return false;
    auto file_holding = [&path](SourceLoc) -> std::string_view { return path; };
    if (!d.map.TagCompilationUnit(*cu, file_holding, CanonicalSourcePath,
                                  d.diag)) {
      return false;
    }
    if (d.unit == nullptr) {
      d.unit = cu;
      continue;
    }
    d.unit->modules.insert(d.unit->modules.end(), cu->modules.begin(),
                           cu->modules.end());
    d.unit->configs.insert(d.unit->configs.end(), cu->configs.begin(),
                           cu->configs.end());
  }
  return d.unit != nullptr;
}

std::string LibraryBoundUnder(const char* liblist) {
  ScratchDir tmp;
  MappedDesign d;
  std::vector<MappedSource> files = {
      {"a.sv", "`line 1 \"b.sv\" 0\nmodule leaf;\nendmodule\n"},
      {"b.sv", "module leaf;\nendmodule\n"},
      {"t.sv", std::string("module t;\n  leaf u();\nendmodule\n"
                           "config cfg;\n  design work.t;\n"
                           "  default liblist ") +
                   liblist + ";\nendconfig\n"},
  };
  if (!AssembleMapped(tmp, d, files)) {
    ADD_FAILURE() << "the mapped files were not assembled";
    return "";
  }
  Elaborator elab(d.arena, d.diag, d.unit);
  std::vector<std::string> order;
  for (auto name : d.map.LibraryDeclarationOrder()) order.emplace_back(name);
  elab.SetLibraryDeclarationOrder(order);
  auto* design = elab.Elaborate(d.unit->configs.front());
  if (design == nullptr || design->top_modules.size() != 1u) {
    ADD_FAILURE() << "configuration cfg gave no single top module";
    return "";
  }
  for (const auto& child : design->top_modules[0]->children) {
    if (child.inst_name == "u" && child.resolved != nullptr) {
      return std::string(child.resolved->library);
    }
  }
  ADD_FAILURE() << "instance u is bound to no module";
  return "";
}

TEST(LineDirectiveElaboration, AFileKeepsItsMappedLibraryUnderAnOverride) {
  EXPECT_EQ(LibraryBoundUnder("libA"), "libA");
  EXPECT_EQ(LibraryBoundUnder("libB"), "libB");
}

}  // namespace
