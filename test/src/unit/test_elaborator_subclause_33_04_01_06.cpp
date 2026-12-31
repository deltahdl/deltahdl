#include <gtest/gtest.h>

#include <cstddef>
#include <initializer_list>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "elaborator/elaborator.h"
#include "elaborator/rtlir.h"
#include "fixture_diagnosed.h"
#include "helpers_config_reports.h"
#include "helpers_reported_error.h"
#include "lexer/lexer.h"
#include "parser/ast_design.h"
#include "parser/parser.h"

using namespace delta;

namespace {

struct BindOnlyChildArgs {
  SourceManager& mgr;
  Arena& arena;
  DiagEngine& diag;
  const std::string& src;
  std::string_view lib0;
  std::string_view lib1;
  std::string_view lib2;
};

CompilationUnit* ParseWithLibraries(const BindOnlyChildArgs& args) {
  auto fid = args.mgr.AddFile("<test>", args.src);
  Lexer lex(args.mgr.FileContent(fid), fid, args.diag);
  Parser parser(lex, args.arena, args.diag);
  auto* cu = parser.Parse();
  cu->modules[0]->library = args.lib0;
  cu->modules[1]->library = args.lib1;
  cu->modules[2]->library = args.lib2;
  PlaceConfigsWithTheirTops(cu);
  return cu;
}

RtlirModule* BindOnlyChild(const BindOnlyChildArgs& args) {
  auto* cu = ParseWithLibraries(args);
  Elaborator elab(args.arena, args.diag, cu);
  auto* design = elab.Elaborate(cu->configs[0]);
  EXPECT_NE(design, nullptr);
  if (design == nullptr) return nullptr;
  EXPECT_EQ(design->top_modules.size(), 1u);
  if (design->top_modules.empty()) return nullptr;
  auto* top = design->top_modules[0];
  EXPECT_EQ(top->children.size(), 1u);
  if (top->children.empty()) return nullptr;
  return top->children[0].resolved;
}

constexpr const char* kSubUsesWidget =
    "module widget; endmodule\n"
    "module widget; endmodule\n"
    "module top; sub u(); endmodule\n"
    "config c; design top; cell sub use widget; endconfig\n";

TEST(ConfigUseClause, UseWithoutLibraryInheritsParentLibrary) {
  SourceManager mgr;
  Arena arena;
  GuardedDiagEngine diag(mgr);
  auto* bound = BindOnlyChild(
      {mgr, arena, diag, kSubUsesWidget, "mainLib", "otherLib", "mainLib"});
  ASSERT_NE(bound, nullptr);
  EXPECT_EQ(bound->name, "widget");
  EXPECT_EQ(bound->library, "mainLib");
}

TEST(ConfigUseClause, InheritedUseLibraryTracksParent) {
  SourceManager mgr;
  Arena arena;
  GuardedDiagEngine diag(mgr);
  auto* bound = BindOnlyChild(
      {mgr, arena, diag, kSubUsesWidget, "mainLib", "otherLib", "otherLib"});
  ASSERT_NE(bound, nullptr);
  EXPECT_EQ(bound->name, "widget");
  EXPECT_EQ(bound->library, "otherLib");
}

TEST(ConfigUseClause, UseDoesNotAlterLibraryList) {
  SourceManager mgr;
  Arena arena;
  GuardedDiagEngine diag(mgr);
  auto fid = mgr.AddFile("<test>",
                         "module w2; endmodule\n"
                         "module other; endmodule\n"
                         "module top; w x(); other o(); endmodule\n"
                         "config c; design top; default liblist libA;"
                         " cell w use libB.w2; endconfig\n");
  Lexer lex(mgr.FileContent(fid), fid, diag);
  Parser parser(lex, arena, diag);
  auto* cu = parser.Parse();
  cu->modules[0]->library = "libB";
  cu->modules[1]->library = "libB";
  cu->modules[2]->library = "libA";
  PlaceConfigsWithTheirTops(cu);

  Elaborator elab(arena, diag, cu);
  auto* design = elab.Elaborate(cu->configs[0]);
  ASSERT_NE(design, nullptr);
  auto* top = design->top_modules[0];
  ASSERT_EQ(top->children.size(), 2u);
  auto* w_bound = top->children[0].resolved;
  ASSERT_NE(w_bound, nullptr);
  EXPECT_EQ(w_bound->name, "w2");
  EXPECT_EQ(w_bound->library, "libB");
  EXPECT_EQ(top->children[1].resolved, nullptr);
  EXPECT_TRUE(ReportedError(diag.Diagnostics(),
                            "default library list (libA) holds no cell 'other'",
                            3, "33.4.1.5"));
}

TEST(ConfigUseClause, UseToMissingTargetLeavesInstanceUnbound) {
  SourceManager mgr;
  Arena arena;
  GuardedDiagEngine diag(mgr);
  auto fid = mgr.AddFile("<test>",
                         "module top; sub u(); endmodule\n"
                         "config c; design top;"
                         " cell sub use libB.absent; endconfig\n");
  Lexer lex(mgr.FileContent(fid), fid, diag);
  Parser parser(lex, arena, diag);
  auto* cu = parser.Parse();
  cu->modules[0]->library = "mainLib";
  PlaceConfigsWithTheirTops(cu);

  Elaborator elab(arena, diag, cu);
  auto* design = elab.Elaborate(cu->configs[0]);
  ASSERT_NE(design, nullptr);
  auto* top = design->top_modules[0];
  ASSERT_EQ(top->children.size(), 1u);
  EXPECT_EQ(top->children[0].resolved, nullptr);
  EXPECT_TRUE(ReportedError(diag.Diagnostics(),
                            "library 'libB' holds no cell 'absent'", 1,
                            "33.4.1.6"));
}

TEST(ConfigUseClause, ConfigSuffixSelectsConfigurationNotSameNamedModule) {
  SourceManager mgr;
  Arena arena;
  GuardedDiagEngine diag(mgr);
  auto fid = mgr.AddFile("<test>",
                         "module leaf; endmodule\n"
                         "module leaf; endmodule\n"
                         "module bot; leaf lf(); endmodule\n"
                         "module top; bot b(); endmodule\n"
                         "config c;\n"
                         "  design top;\n"
                         "  default liblist libA;\n"
                         "  instance top.b use lib1.bot:config;\n"
                         "endconfig\n"
                         "config bot;\n"
                         "  design lib1.bot;\n"
                         "  default liblist libB;\n"
                         "endconfig\n");
  Lexer lex(mgr.FileContent(fid), fid, diag);
  Parser parser(lex, arena, diag);
  auto* cu = parser.Parse();
  ASSERT_FALSE(diag.HasErrors());
  ASSERT_EQ(cu->modules.size(), 4u);
  cu->modules[0]->library = "libA";
  cu->modules[1]->library = "libB";
  cu->modules[2]->library = "lib1";
  cu->modules[3]->library = "libTop";
  PlaceConfigsWithTheirTops(cu);

  Elaborator elab(arena, diag, cu);
  auto* design = elab.Elaborate(cu->configs[0]);
  ASSERT_NE(design, nullptr);
  ASSERT_FALSE(design->top_modules.empty());
  auto* top = design->top_modules[0];
  ASSERT_EQ(top->children.size(), 1u);

  auto* bot = top->children[0].resolved;
  ASSERT_NE(bot, nullptr);
  EXPECT_EQ(bot->name, "bot");
  EXPECT_EQ(bot->library, "lib1");

  ASSERT_EQ(bot->children.size(), 1u);
  auto* leaf = bot->children[0].resolved;
  ASSERT_NE(leaf, nullptr);
  EXPECT_EQ(leaf->library, "libB");
}

TEST(ConfigUseClause, InstanceUseClauseBindsExactLibraryAndCell) {
  SourceManager mgr;
  Arena arena;
  GuardedDiagEngine diag(mgr);
  auto fid = mgr.AddFile("<test>",
                         "module widget; endmodule\n"
                         "module widget; endmodule\n"
                         "module top; widget u(); endmodule\n"
                         "config c; design top;"
                         " instance top.u use libB.widget; endconfig\n");
  Lexer lex(mgr.FileContent(fid), fid, diag);
  Parser parser(lex, arena, diag);
  auto* cu = parser.Parse();
  ASSERT_FALSE(diag.HasErrors());
  cu->modules[0]->library = "libA";
  cu->modules[1]->library = "libB";
  cu->modules[2]->library = "libTop";
  PlaceConfigsWithTheirTops(cu);

  Elaborator elab(arena, diag, cu);
  auto* design = elab.Elaborate(cu->configs[0]);
  ASSERT_NE(design, nullptr);
  auto* top = design->top_modules[0];
  ASSERT_EQ(top->children.size(), 1u);
  auto* bound = top->children[0].resolved;
  ASSERT_NE(bound, nullptr);
  EXPECT_EQ(bound->name, "widget");
  EXPECT_EQ(bound->library, "libB");
}

TEST(ConfigUseClause, InstanceUseWithoutLibraryInheritsParentLibrary) {
  SourceManager mgr;
  Arena arena;
  GuardedDiagEngine diag(mgr);
  auto fid = mgr.AddFile("<test>",
                         "module bar; endmodule\n"
                         "module foo; endmodule\n"
                         "module top; foo u(); endmodule\n"
                         "config c; design top;"
                         " instance top.u use bar; endconfig\n");
  Lexer lex(mgr.FileContent(fid), fid, diag);
  Parser parser(lex, arena, diag);
  auto* cu = parser.Parse();
  ASSERT_FALSE(diag.HasErrors());
  cu->modules[0]->library = "libP";
  cu->modules[1]->library = "libP";
  cu->modules[2]->library = "libP";
  PlaceConfigsWithTheirTops(cu);

  Elaborator elab(arena, diag, cu);
  auto* design = elab.Elaborate(cu->configs[0]);
  ASSERT_NE(design, nullptr);
  auto* top = design->top_modules[0];
  ASSERT_EQ(top->children.size(), 1u);
  auto* bound = top->children[0].resolved;
  ASSERT_NE(bound, nullptr);
  EXPECT_EQ(bound->name, "bar");
  EXPECT_EQ(bound->library, "libP");
}

TEST(ConfigUseClause, UseNamingNoCellReportsTheClausesTarget) {
  auto diags = ConfigElaborationReports(
      "module adder; endmodule\n"
      "module top; adder a1(); endmodule\n"
      "config cfg; design work.top; instance top.a1 use work.nosuch; "
      "endconfig\n");
  EXPECT_TRUE(ReportedError(diags, "library 'work' holds no cell 'nosuch'", 2,
                            "33.4.1.6"));
}

TEST(ConfigUseClause, UseNamingAnAbsentLibraryReportsThatLibrary) {
  auto diags = ConfigElaborationReports(
      "module adder; endmodule\n"
      "module top; adder a1(); endmodule\n"
      "config cfg; design work.top; instance top.a1 use gateLib.adder; "
      "endconfig\n");
  EXPECT_TRUE(ReportedError(diags, "library 'gateLib' holds no cell 'adder'", 2,
                            "33.4.1.6"));
}

RtlirDesign* ElaborateWithPrimitives(
    ConfigElaboration& run, const std::string& src,
    std::initializer_list<std::string_view> udp_libs, std::string_view lib) {
  auto fid = run.mgr.AddFile("<test>", src);
  Lexer lex(run.mgr.FileContent(fid), fid, run.diag);
  Parser parser(lex, run.arena, run.diag);
  auto* cu = parser.Parse();
  size_t i = 0;
  for (std::string_view udp_lib : udp_libs) cu->udps[i++]->library = udp_lib;
  for (auto* mod : cu->modules) mod->library = lib;
  for (auto* cfg : cu->configs) cfg->library = lib;
  Elaborator elab(run.arena, run.diag, cu);
  return elab.Elaborate(cu->configs[0]);
}

TEST(ConfigUseClause, InstanceClauseBindsAnInstanceToAPrimitive) {
  ConfigElaboration run;
  auto* design = ElaborateWithPrimitives(
      run,
      "primitive prim(output o, input i); table 0:0; 1:1; endtable "
      "endprimitive\n"
      "module foo(output o, input i); assign o = i; endmodule\n"
      "module top; wire o, i; foo a(o, i); endmodule\n"
      "config c; design work.top; instance top.a use prim; endconfig\n",
      {"work"}, "work");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(run.diag.HasErrors());
  const RtlirModule* top = design->top_modules[0];
  ASSERT_EQ(top->udp_insts.size(), 1u);
  EXPECT_EQ(top->udp_insts[0].decl->name, "prim");
}

TEST(ConfigUseClause, InstanceClauseReachesAnEarlierDeclaredPrimitive) {
  ConfigElaboration run;
  auto* design = ElaborateWithPrimitives(
      run,
      "primitive u_and(output o, input a); table 0:0; 1:1; endtable "
      "endprimitive\n"
      "primitive u_and(output o, input a); table 0:1; 1:0; endtable "
      "endprimitive\n"
      "module top; wire o, a; u_and u(o, a); endmodule\n"
      "config c; design rtlLib.top; default liblist rtlLib;\n"
      "  instance top.u liblist gateLib; endconfig\n",
      {"rtlLib", "gateLib"}, "rtlLib");
  ASSERT_NE(design, nullptr);
  const RtlirModule* top = design->top_modules[0];
  ASSERT_EQ(top->udp_insts.size(), 1u);
  EXPECT_EQ(top->udp_insts[0].decl->library, "gateLib");
}

TEST(ConfigUseClause, EachUseClauseThatFindsNoCellIsReported) {
  const auto kReports = ConfigElaborationReports(
      "module top;\n"
      "  a_cell a();\n"
      "  b_cell b();\n"
      "  c_cell c();\n"
      "  d_cell d();\n"
      "endmodule\n"
      "config cfg;\n"
      "  design work.top;\n"
      "  instance top.a use work.inner:config;\n"
      "  instance top.b use no_b;\n"
      "  cell c_cell use no_c;\n"
      "  cell otherLib.d_cell use otherLib.no_d;\n"
      "endconfig\n"
      "config inner;\n"
      "  design work.gone;\n"
      "endconfig\n");
  EXPECT_TRUE(ReportedError(kReports,
                            "unknown module 'a_cell': the configuration binds "
                            "instance 'top.a' to work.gone, and library "
                            "'work' holds no cell 'gone'",
                            2, "33.4.1.6"));
  EXPECT_TRUE(ReportedError(kReports,
                            "unknown module 'b_cell': the configuration binds "
                            "instance 'top.b' to work.no_b, and library "
                            "'work' holds no cell 'no_b'",
                            3, "33.4.1.6"));
  EXPECT_TRUE(ReportedError(kReports,
                            "unknown module 'c_cell': the configuration binds "
                            "instance 'top.c' to work.no_c, and library "
                            "'work' holds no cell 'no_c'",
                            4, "33.4.1.6"));
  EXPECT_TRUE(ReportedError(kReports,
                            "unknown module 'd_cell': the configuration's "
                            "parent cell's library (work) holds no cell "
                            "'d_cell' for instance 'top.d'",
                            5, "33.4.1.5"));
}

TEST(ConfigUseClause, TheInterfacePortsOfACellAClauseBindsAreChecked) {
  const std::string kDesign =
      "interface ifc; logic s; modport mp(input s); endinterface\n"
      "interface bus; logic s; modport mp(input s); endinterface\n"
      "module leaf(input logic a, ifc.mp p); endmodule\n"
      "module twin(input logic a, ifc.mp p); endmodule\n"
      "module top;\n"
      "  logic x;\n"
      "  ifc i();\n"
      "  bus b();\n"
      "  leaf u(.a(x));\n"
      "  leaf v(.a(x), .p(x));\n"
      "  leaf w(.a(x), .p(b));\n"
      "  leaf y(.a(x), .p(i));\n"
      "endmodule\n"
      "config c;\n"
      "  design work.top;\n";
  for (const char* rules : {"", "  cell leaf use work.twin;\n",
                            "  instance top.u use work.leaf;\n"
                            "  instance top.v use work.leaf;\n"
                            "  instance top.w use work.leaf;\n"
                            "  instance top.y use work.leaf;\n",
                            "  instance top.u use work.twin;\n"
                            "  instance top.v use work.twin;\n"
                            "  instance top.w use work.twin;\n"
                            "  instance top.y use work.twin;\n"}) {
    SCOPED_TRACE(rules);
    const auto kReports =
        ConfigElaborationReports(kDesign + rules + "endconfig\n");
    EXPECT_TRUE(ReportedError(kReports,
                              "interface port 'p' of module 'leaf' cannot be "
                              "left unconnected",
                              9, "23.3.3.4"));
    EXPECT_TRUE(ReportedError(kReports,
                              "interface port 'p' must be connected to an "
                              "interface instance or interface port",
                              10, "23.3.3.4"));
    EXPECT_TRUE(ReportedError(kReports,
                              "interface port 'p' requires interface type "
                              "'ifc' but is connected to instance of type "
                              "'bus'",
                              11, "23.3.3.4"));
    ExpectNoErrorOn(kReports, {12});
  }
}

TEST(ConfigUseClause, APackagesTypeNamesNoInterfaceInACellAClauseBinds) {
  const std::string kDesign =
      "package p; typedef logic [3:0] w; class C; endclass endpackage\n"
      "interface w; logic s; endinterface\n"
      "interface C; logic s; endinterface\n"
      "module leaf(w q, input p::w v, input var p::C h); endmodule\n"
      "module twin(w q, input p::w v, input var p::C h); endmodule\n"
      "module top;\n"
      "  w i();\n"
      "  logic [3:0] n;\n"
      "  p::C c;\n"
      "  leaf u(.q(i), .v(n), .h(c));\n"
      "endmodule\n"
      "config cfg;\n"
      "  design work.top;\n";
  for (const char* rules : {"", "  instance top.u use work.twin;\n"}) {
    SCOPED_TRACE(rules);
    ExpectNoErrorOn(ConfigElaborationReports(kDesign + rules + "endconfig\n"),
                    {4, 5, 10});
  }
}

TEST(ConfigUseClause, AModportsInputIsNoTargetInACellAClauseBinds) {
  const auto kReports = ConfigElaborationReports(
      "interface ifc; logic s; modport mp(input s); endinterface\n"
      "module leaf(ifc.mp p);\n"
      "  initial p.s = 1;\n"
      "endmodule\n"
      "module top;\n"
      "  ifc i();\n"
      "  leaf u(.p(i));\n"
      "endmodule\n"
      "config c;\n"
      "  design work.top;\n"
      "  instance top.u use work.leaf;\n"
      "endconfig\n");
  EXPECT_TRUE(ReportedError(kReports,
                            "'s' is an input of modport 'mp' of interface "
                            "'ifc' and cannot be the target of an assignment",
                            3, "25.5"));
}

TEST(ConfigUseClause, ACellClauseBindsAPrimitiveOfAnotherLibrary) {
  ConfigElaboration run;
  auto* design = ElaborateWithPrimitives(
      run,
      "primitive prim(output y, input a); table 0:0; 1:1; endtable "
      "endprimitive\n"
      "extern primitive prim(output y, input a);\n"
      "primitive prim(output y, input a); table 0:1; 1:0; endtable "
      "endprimitive\n"
      "module top; wire y, a; prim p(y, a); endmodule\n"
      "config c; design top; cell libA.prim use libB.prim; endconfig\n",
      {"libA", "libB", "libB"}, "libA");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(run.diag.HasErrors());
  const RtlirModule* top = design->top_modules[0];
  ASSERT_EQ(top->udp_insts.size(), 1u);
  EXPECT_EQ(top->udp_insts[0].decl->library, "libB");
  EXPECT_FALSE(top->udp_insts[0].decl->is_extern);
}

}  // namespace
