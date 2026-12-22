#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "common/envelope_viewport.h"
#include "helpers_held_library.h"
#include "parser/precompiled_library.h"

using namespace delta;

namespace {

constexpr std::string_view kPrimitivePorts = "(output o, input i)";

std::string CellText(std::string_view kind, std::string_view name,
                     size_t lines_above) {
  std::string_view ports;
  std::string_view body;
  if (kind == "config") body = "  design m;\n";
  if (kind == "primitive") {
    ports = kPrimitivePorts;
    body = "  table\n    0 : 0;\n    1 : 1;\n  endtable\n";
  }
  return std::format("{}{} {}{};\n{}end{}\n", std::string(lines_above, '\n'),
                     kind, name, ports, body, kind);
}

std::string ExternText(std::string_view kind, std::string_view name,
                       size_t lines_above) {
  const std::string_view kPorts =
      kind == "primitive" ? kPrimitivePorts : std::string_view();
  return std::format("{}extern {} {}{};\n", std::string(lines_above, '\n'),
                     kind, name, kPorts);
}

template <typename Decl>
void ListCells(const std::vector<Decl*>& cells,
               std::vector<std::string>& listed) {
  for (const Decl* cell : cells) {
    std::string_view how;
    if constexpr (requires { cell->is_extern; }) {
      if (cell->is_extern) how = "extern ";
    }
    listed.push_back(std::format("{}{}.{}:{}", how, cell->library, cell->name,
                                 cell->range.start.line));
  }
}

std::vector<std::string> CellsHeldIn(const HeldLibrary& held) {
  HeldCells cells;
  EXPECT_TRUE(cells.Load(held));
  EXPECT_FALSE(cells.diag.HasErrors());
  std::vector<std::string> listed;
  ListCells(cells.target.modules, listed);
  ListCells(cells.target.interfaces, listed);
  ListCells(cells.target.programs, listed);
  ListCells(cells.target.checkers, listed);
  ListCells(cells.target.udps, listed);
  ListCells(cells.target.packages, listed);
  ListCells(cells.target.configs, listed);
  return listed;
}

TEST(RecompiledCell, ReplacesOnlyTheCellOfItsNameInItsLibrary) {
  for (std::string_view kind : {"module", "interface", "program", "checker",
                                "primitive", "package", "config"}) {
    HeldLibrary held;
    held.Hold(CellText(kind, "y", 0) + CellText(kind, "x", 0), "L");
    held.Hold(CellText(kind, "x", 0), "other");
    held.Hold(CellText(kind, "x", 2), "L");
    EXPECT_EQ(CellsHeldIn(held),
              (std::vector<std::string>{"L.y:1", "other.x:1", "L.x:3"}))
        << kind;
  }
}

TEST(SeparateCompilationTool, RecompiledCellReplacesTheEarlierOne) {
  HeldLibrary held;
  held.Hold(
      "module adder; wire q1; endmodule\n"
      "module top; adder a(); endmodule\n",
      "L");
  held.Hold("module adder; endmodule\n", "other");
  held.Hold("module adder #(parameter W = 1); wire q1, q2; endmodule\n", "L");

  HeldCells cells;
  ASSERT_TRUE(cells.Load(held));
  ASSERT_EQ(cells.target.modules.size(), 3u);
  int adders_in_l = 0;
  for (const auto* m : cells.target.modules) {
    if (m->name != "adder" || m->library != "L") continue;
    ++adders_in_l;
    EXPECT_EQ(m->params.size(), 1u);
  }
  EXPECT_EQ(adders_in_l, 1);
}

TEST(RecompiledCell, AModuleReplacesAnInterfaceOfItsName) {
  HeldLibrary held;
  held.Hold(CellText("interface", "x", 0), "L");
  held.Hold(CellText("module", "x", 2), "L");
  EXPECT_EQ(CellsHeldIn(held), std::vector<std::string>{"L.x:3"});
}

TEST(RecompiledCell, AModuleAndAPackageOfOneNameStandBesideEachOther) {
  HeldLibrary held;
  held.Hold(CellText("package", "x", 0), "L");
  held.Hold(CellText("module", "x", 2), "L");
  held.Hold(CellText("package", "x", 4), "L");
  EXPECT_EQ(CellsHeldIn(held), (std::vector<std::string>{"L.x:3", "L.x:5"}));
}

constexpr std::string_view kExternKinds[] = {"module", "interface", "program",
                                             "primitive"};

TEST(ExternInALibrary, ALaterDeclarationLeavesTheCellItDeclares) {
  for (std::string_view kind : kExternKinds) {
    HeldLibrary held;
    held.Hold(CellText(kind, "x", 0), "L");
    held.Hold(ExternText(kind, "x", 2), "L");
    EXPECT_EQ(CellsHeldIn(held),
              (std::vector<std::string>{"L.x:1", "extern L.x:3"}))
        << kind;
  }
}

TEST(ExternInALibrary, ALaterDeclarationReplacesOnlyItsEarlierForm) {
  for (std::string_view kind : kExternKinds) {
    HeldLibrary held;
    held.Hold(ExternText(kind, "y", 0) + ExternText(kind, "x", 0), "L");
    held.Hold(ExternText(kind, "x", 0), "other");
    held.Hold(ExternText(kind, "x", 2), "L");
    EXPECT_EQ(CellsHeldIn(held),
              (std::vector<std::string>{"extern L.y:1", "extern other.x:1",
                                        "extern L.x:3"}))
        << kind;
  }
}

TEST(ExternInALibrary, ADeclarationStaysWhenItsCellIsCompiledAfterIt) {
  for (std::string_view kind : kExternKinds) {
    HeldLibrary held;
    held.Hold(ExternText(kind, "x", 0), "L");
    held.Hold(CellText(kind, "x", 2), "L");
    EXPECT_EQ(CellsHeldIn(held),
              (std::vector<std::string>{"extern L.x:1", "L.x:3"}))
        << kind;
  }
}

TEST(ExternInALibrary, ADeclarationGoesWithTheTextOfTheCellReplaced) {
  for (std::string_view kind : kExternKinds) {
    HeldLibrary held;
    held.Hold(ExternText(kind, "x", 0) + CellText(kind, "x", 0), "L");
    held.Hold(CellText(kind, "x", 2), "L");
    EXPECT_EQ(CellsHeldIn(held), std::vector<std::string>{"L.x:3"}) << kind;
  }
}

PrecompiledViewport ViewportOver(std::string_view object, uint32_t first_line,
                                 uint32_t last_line) {
  PrecompiledViewport viewport;
  viewport.object = std::string(object);
  viewport.access = "r";
  viewport.line = first_line;
  viewport.first_line = first_line;
  viewport.last_line = last_line;
  return viewport;
}

std::vector<std::string> ViewportsLeftAfter(std::string_view recompiled) {
  PrecompiledDirectives directives;
  directives.viewports = {ViewportOver("secret.inner", 3, 5),
                          ViewportOver("inner", 4, 4),
                          ViewportOver("before.q", 1, 7)};
  HeldLibrary held;
  held.Hold(
      "module before;\n"
      "endmodule\n"
      "module secret;\n"
      "  wire inner;\n"
      "endmodule\n"
      "module after;\n"
      "endmodule\n",
      "L", directives);
  PrecompiledDirectives beside;
  beside.viewports = {ViewportOver("apart.q", 1, 2)};
  held.Hold("module apart;\nendmodule\n", "L", beside);
  held.Hold(recompiled, "L");
  HeldCells cells;
  EXPECT_TRUE(cells.Load(held));
  std::vector<std::string> objects;
  for (const EnvelopeViewport& viewport : cells.mgr.Viewports()) {
    objects.push_back(viewport.object);
  }
  return objects;
}

TEST(RecompiledCell, TakesTheViewportsOfItsEnvelopesWithIt) {
  EXPECT_EQ(ViewportsLeftAfter("module secret;\nendmodule\n"),
            (std::vector<std::string>{"before.q", "apart.q"}));
}

TEST(RecompiledCell, LeavesTheViewportsOfAnEnvelopeAfterIt) {
  EXPECT_EQ(ViewportsLeftAfter("module before;\nendmodule\n"),
            (std::vector<std::string>{"secret.inner", "inner", "apart.q"}));
}

TEST(RecompiledCell, LeavesTheViewportsOfAnEnvelopeBeforeIt) {
  EXPECT_EQ(ViewportsLeftAfter("module after;\nendmodule\n"),
            (std::vector<std::string>{"secret.inner", "inner", "before.q",
                                      "apart.q"}));
}

TEST(RecompiledCell, OfANewNameLeavesEveryViewport) {
  EXPECT_EQ(ViewportsLeftAfter("module unmet;\nendmodule\n"),
            (std::vector<std::string>{"secret.inner", "inner", "before.q",
                                      "apart.q"}));
}

TEST(ExternInALibrary, ADeclarationLeavesTheViewportsOfItsCell) {
  EXPECT_EQ(ViewportsLeftAfter("extern module secret;\n"),
            (std::vector<std::string>{"secret.inner", "inner", "before.q",
                                      "apart.q"}));
}

}  // namespace
