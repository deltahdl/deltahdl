#include <gtest/gtest.h>

#include <filesystem>
#include <string>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/elaborator.h"
#include "elaborator/rtlir.h"
#include "fixture_library_command_line.h"
#include "fixture_scratch_dir.h"
#include "helpers_reported_error.h"

using namespace delta;
namespace fs = std::filesystem;

namespace {

struct HierarchySources {
  fs::path top;
  fs::path mid;
  fs::path leaf;
};

HierarchySources WriteHierarchy(ScratchDir& tmp) {
  tmp.Write("lib.map", "library rtlLib src/*.v;\n");
  HierarchySources s;
  s.leaf = tmp.Write("src/leaf.v",
                     "module leaf;\n"
                     "endmodule\n");
  s.mid = tmp.Write("src/mid.v",
                    "module mid;\n"
                    "  leaf l();\n"
                    "endmodule\n");
  s.top = tmp.Write("src/top.v",
                    "module top;\n"
                    "  mid m();\n"
                    "endmodule\n");
  return s;
}

TEST(LibraryCommandLineBinding, TopIsLocatedOnceTheWholeCommandLineIsCompiled) {
  ScratchDir tmp;
  auto s = WriteHierarchy(tmp);

  LibraryCommandLine h;
  ASSERT_TRUE(h.CompileUnderMap(tmp.dir / "lib.map", {s.leaf, s.mid, s.top}));
  ASSERT_FALSE(h.diag.HasErrors());

  Elaborator elab(h.arena, h.diag, h.unit);
  auto* design = elab.Elaborate("");
  ASSERT_FALSE(h.diag.HasErrors());
  ASSERT_NE(design, nullptr);
  ASSERT_EQ(design->top_modules.size(), 1u);
  EXPECT_EQ(design->top_modules[0]->name, "top");
}

TEST(LibraryCommandLineBinding, EachInstanceBindsAsTheHierarchyIsDescended) {
  ScratchDir tmp;
  auto s = WriteHierarchy(tmp);

  LibraryCommandLine h;
  ASSERT_TRUE(h.CompileUnderMap(tmp.dir / "lib.map", {s.leaf, s.mid, s.top}));

  Elaborator elab(h.arena, h.diag, h.unit);
  auto* design = elab.Elaborate("");
  ASSERT_FALSE(h.diag.HasErrors());
  ASSERT_NE(design, nullptr);
  EXPECT_EQ(design->all_modules.size(), 3u);
  EXPECT_TRUE(design->all_modules.contains("top"));
  EXPECT_TRUE(design->all_modules.contains("mid"));
  EXPECT_TRUE(design->all_modules.contains("leaf"));
}

TEST(LibraryCommandLineBinding, CellNoInstanceNamesIsATopOfItsOwn) {
  ScratchDir tmp;
  auto s = WriteHierarchy(tmp);
  auto spare = tmp.Write("src/spare.v",
                         "module spare;\n"
                         "endmodule\n");

  LibraryCommandLine h;
  ASSERT_TRUE(
      h.CompileUnderMap(tmp.dir / "lib.map", {s.leaf, s.mid, s.top, spare}));

  Elaborator elab(h.arena, h.diag, h.unit);
  auto* design = elab.Elaborate("");
  ASSERT_FALSE(h.diag.HasErrors());
  ASSERT_NE(design, nullptr);
  ASSERT_EQ(design->top_modules.size(), 2u);
  EXPECT_EQ(design->top_modules[0]->name, "top");
  EXPECT_EQ(design->top_modules[1]->name, "spare");
}

TEST(LibraryCommandLineBinding, CellOffThisCommandLineCannotBind) {
  ScratchDir tmp;
  auto s = WriteHierarchy(tmp);

  LibraryCommandLine h;
  ASSERT_TRUE(h.CompileUnderMap(tmp.dir / "lib.map", {s.mid, s.top}));
  ASSERT_FALSE(h.diag.HasErrors());

  Elaborator elab(h.arena, h.diag, h.unit);
  elab.Elaborate("");
  EXPECT_TRUE(ReportedError(h.Reports(), "unknown module 'leaf'", 2, "23.3.2"));
}

TEST(LibraryCommandLineBinding, HierarchySpanningTwoLibrariesBindsFromBoth) {
  ScratchDir tmp;
  tmp.Write("lib.map",
            "library rtlLib rtl/*.v;\n"
            "library gateLib gate/*.vg;\n");
  auto gate = tmp.Write("gate/adder.vg",
                        "module adder;\n"
                        "endmodule\n");
  auto top = tmp.Write("rtl/top.v",
                       "module top;\n"
                       "  adder a1();\n"
                       "endmodule\n");

  LibraryCommandLine h;
  ASSERT_TRUE(h.CompileUnderMap(tmp.dir / "lib.map", {gate, top}));
  ASSERT_FALSE(h.diag.HasErrors());

  Elaborator elab(h.arena, h.diag, h.unit);
  auto* design = elab.Elaborate("");
  ASSERT_FALSE(h.diag.HasErrors());
  ASSERT_NE(design, nullptr);
  ASSERT_EQ(design->top_modules.size(), 1u);
  EXPECT_EQ(design->top_modules[0]->name, "top");
  EXPECT_TRUE(design->all_modules.contains("adder"));
}

TEST(LibraryCommandLineBinding, EveryInstanceMetIsBoundNotOnlyTheFirstOfACell) {
  ScratchDir tmp;
  tmp.Write("lib.map", "library rtlLib src/*.v;\n");
  auto child = tmp.Write("src/child.v",
                         "module child;\n"
                         "endmodule\n");
  auto other = tmp.Write("src/other.v",
                         "module other;\n"
                         "endmodule\n");
  auto top = tmp.Write("src/top.v",
                       "module top;\n"
                       "  child c1();\n"
                       "  child c2();\n"
                       "  other o1();\n"
                       "endmodule\n");

  LibraryCommandLine h;
  ASSERT_TRUE(h.CompileUnderMap(tmp.dir / "lib.map", {child, other, top}));

  Elaborator elab(h.arena, h.diag, h.unit);
  auto* design = elab.Elaborate("");
  ASSERT_FALSE(h.diag.HasErrors());
  ASSERT_NE(design, nullptr);
  ASSERT_EQ(design->top_modules.size(), 1u);
  ASSERT_EQ(design->top_modules[0]->children.size(), 3u);
  EXPECT_EQ(design->top_modules[0]->children[0].inst_name, "c1");
  EXPECT_NE(design->top_modules[0]->children[0].resolved, nullptr);
  EXPECT_EQ(design->top_modules[0]->children[1].inst_name, "c2");
  EXPECT_NE(design->top_modules[0]->children[1].resolved, nullptr);
  EXPECT_EQ(design->top_modules[0]->children[2].inst_name, "o1");
  EXPECT_NE(design->top_modules[0]->children[2].resolved, nullptr);
}

struct CellKindSource {
  const char* declaration;
  const char* instantiation;
};

constexpr CellKindSource kInterfaceCell{"interface ifc;\nendinterface\n",
                                        "  ifc i();\n"};
constexpr CellKindSource kProgramCell{"program pgm;\nendprogram\n",
                                      "  pgm p();\n"};
constexpr CellKindSource kCheckerCell{"checker chk;\nendchecker\n",
                                      "  chk c();\n"};
constexpr CellKindSource kPrimitiveCell{
    "primitive prim(output y, input a);\n"
    "  table 0 : 0; 1 : 1; endtable\n"
    "endprimitive\n",
    "  wire y, a; prim p(y, a);\n"};

std::vector<Diagnostic> BindCell(const CellKindSource& cell,
                                 bool cell_on_this_line) {
  ScratchDir tmp;
  tmp.Write("lib.map", "library rtlLib src/*.v;\n");
  auto decl = tmp.Write("src/cell.v", cell.declaration);
  auto top = tmp.Write("src/top.v", std::string("module top;\n") +
                                        cell.instantiation + "endmodule\n");
  LibraryCommandLine h;
  std::vector<fs::path> line{top};
  if (cell_on_this_line) line.insert(line.begin(), decl);
  EXPECT_TRUE(h.CompileUnderMap(tmp.dir / "lib.map", line));
  if (h.unit == nullptr) return h.Reports();
  Elaborator elab(h.arena, h.diag, h.unit);
  elab.Elaborate("top");
  return h.Reports();
}

bool HasAnError(const std::vector<Diagnostic>& diags) {
  for (const auto& d : diags) {
    if (d.severity == DiagSeverity::kError) return true;
  }
  return false;
}

TEST(LibraryCommandLineBinding, InterfaceOffThisCommandLineCannotBind) {
  EXPECT_TRUE(ReportedError(BindCell(kInterfaceCell, false),
                            "unknown module 'ifc'", 2, "23.3.2"));
}

TEST(LibraryCommandLineBinding, InterfaceOnThisCommandLineBinds) {
  EXPECT_FALSE(HasAnError(BindCell(kInterfaceCell, true)));
}

TEST(LibraryCommandLineBinding, ProgramOffThisCommandLineCannotBind) {
  EXPECT_TRUE(ReportedError(BindCell(kProgramCell, false),
                            "unknown module 'pgm'", 2, "23.3.2"));
}

TEST(LibraryCommandLineBinding, ProgramOnThisCommandLineBinds) {
  EXPECT_FALSE(HasAnError(BindCell(kProgramCell, true)));
}

TEST(LibraryCommandLineBinding, CheckerOffThisCommandLineCannotBind) {
  EXPECT_TRUE(ReportedError(BindCell(kCheckerCell, false),
                            "unknown module 'chk'", 2, "23.3.2"));
}

TEST(LibraryCommandLineBinding, CheckerOnThisCommandLineBinds) {
  EXPECT_FALSE(HasAnError(BindCell(kCheckerCell, true)));
}

TEST(LibraryCommandLineBinding, PrimitiveOffThisCommandLineCannotBind) {
  EXPECT_TRUE(ReportedError(BindCell(kPrimitiveCell, false),
                            "unknown module 'prim'", 2, "23.3.2"));
}

TEST(LibraryCommandLineBinding, PrimitiveOnThisCommandLineBinds) {
  EXPECT_FALSE(HasAnError(BindCell(kPrimitiveCell, true)));
}

}  // namespace
