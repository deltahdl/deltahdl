#include <gtest/gtest.h>

#include <cstddef>
#include <string>

#include "fixture_parser.h"
#include "helpers_parser_verify.h"
#include "helpers_reported_error.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

using namespace delta;

namespace {

TEST(ElaborationSeverityTask, ElabSeverityFatal) {
  auto r = Parse(
      "module m;\n"
      "  $fatal(1, \"assertion failed\");\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->modules[0]->items.size(), 1u);
  EXPECT_EQ(r.cu->modules[0]->items[0]->kind, ModuleItemKind::kElabSystemTask);
}

TEST(ElaborationSeverityTask, ElabSeverityAllForms) {
  auto r = Parse(
      "module m;\n"
      "  $fatal;\n"
      "  $error(\"err\");\n"
      "  $warning(\"warn\");\n"
      "  $info;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->modules[0]->items.size(), 4u);
  for (size_t i = 0; i < 4; ++i) {
    EXPECT_EQ(r.cu->modules[0]->items[i]->kind,
              ModuleItemKind::kElabSystemTask);
  }
}

TEST(ElaborationSeverityTask, ProgramElabSeverityTask) {
  auto r = Parse(
      "program prg;\n"
      "  $info(\"program loaded\");\n"
      "endprogram\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->programs.size(), 1u);
  EXPECT_TRUE(
      HasItemOfKind(r.cu->programs[0]->items, ModuleItemKind::kElabSystemTask));
}

TEST(ElaborationSeverityTask, FatalFinishNumberZero) {
  auto r = Parse(
      "module m;\n"
      "  $fatal(0);\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(
      HasItemOfKind(r.cu->modules[0]->items, ModuleItemKind::kElabSystemTask));
}

TEST(ElaborationSeverityTask, FatalFinishNumberTwo) {
  auto r = Parse(
      "module m;\n"
      "  $fatal(2);\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(
      HasItemOfKind(r.cu->modules[0]->items, ModuleItemKind::kElabSystemTask));
}

TEST(ElaborationSeverityTask, FatalFinishNumberOnly) {
  auto r = Parse(
      "module m;\n"
      "  $fatal(1);\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(
      HasItemOfKind(r.cu->modules[0]->items, ModuleItemKind::kElabSystemTask));
}

TEST(ElaborationSeverityTask, ErrorNoArgs) {
  auto r = Parse(
      "module m;\n"
      "  $error;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(
      HasItemOfKind(r.cu->modules[0]->items, ModuleItemKind::kElabSystemTask));
}

TEST(ElaborationSeverityTask, FatalWithFinishNumberAndMultipleArgs) {
  auto r = Parse(
      "module m;\n"
      "  $fatal(2, \"fmt %0d %0d\", 1, 2);\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(
      HasItemOfKind(r.cu->modules[0]->items, ModuleItemKind::kElabSystemTask));
}

TEST(BindDirective, BindDirectiveParameterized) {
  auto r = Parse("bind target_mod my_checker #(8) chk_i(.clk(clk));\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->bind_directives.size(), 1u);
  auto* inst = r.cu->bind_directives[0]->instantiation;
  ASSERT_NE(inst, nullptr);
  EXPECT_EQ(inst->inst_params.size(), 1u);
}

TEST(BindDirective, BindDirectiveHasSourceLoc) {
  auto r = Parse("bind target_mod chk chk_i(.a(s));\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->bind_directives.size(), 1u);
  EXPECT_NE(r.cu->bind_directives[0]->loc.line, 0u);
}

TEST(BindDirective, MultipleBindDirectives) {
  auto r = Parse(
      "bind mod1 chk1 c1(.a(s));\n"
      "bind mod2 chk2 c2(.a(s));\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->bind_directives.size(), 2u);
  EXPECT_EQ(r.cu->bind_directives[0]->target.path, "mod1");
  EXPECT_EQ(r.cu->bind_directives[1]->target.path, "mod2");
}

TEST(BindDirective, BindMixedWithOtherDescriptions) {
  auto r = Parse(
      "module m; endmodule\n"
      "bind m checker_mod chk_i(.a(sig));\n"
      "package p; endpackage\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_EQ(r.cu->modules.size(), 1u);
  EXPECT_EQ(r.cu->bind_directives.size(), 1u);
  EXPECT_EQ(r.cu->packages.size(), 1u);
}

TEST(BindDirective, BindDirectiveWithAttributes) {
  auto r = Parse(
      "module m; endmodule\n"
      "module checker_m; endmodule\n"
      "(* synthesis *) bind m checker_m inst(.*);\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_EQ(r.cu->bind_directives.size(), 1u);
}

TEST(BindDirective, BindTargetInterfaceScope) {
  auto r = Parse(
      "interface ifc; endinterface\n"
      "bind ifc checker_mod chk_i(.a(sig));\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->bind_directives.size(), 1u);
  EXPECT_EQ(r.cu->bind_directives[0]->target.path, "ifc");
}

TEST(BindDirective, BindEmptyPortList) {
  auto r = Parse("bind target_mod checker_mod chk_i();\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->bind_directives.size(), 1u);
}

TEST(BindDirective, BindWithWildcardPorts) {
  auto r = Parse("bind target_mod checker_mod chk_i(.*);\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->bind_directives.size(), 1u);
}

TEST(BindDirective, BindTargetInstanceWithBitSelect) {
  auto r = Parse("bind target[0] checker_mod chk_i(.a(sig));\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->bind_directives.size(), 1u);
  EXPECT_EQ(r.cu->bind_directives[0]->target.path, "target");
  ASSERT_EQ(r.cu->bind_directives[0]->target.segments.size(), 1u);
  EXPECT_EQ(r.cu->bind_directives[0]->target.segments[0].selects.size(), 1u);
}

TEST(BindDirective, BindTargetHierarchicalWithBitSelect) {
  auto r = Parse("bind top.dut[2] checker_mod chk(.a(sig));\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->bind_directives.size(), 1u);
  EXPECT_EQ(r.cu->bind_directives[0]->target.path, "top.dut");
  ASSERT_EQ(r.cu->bind_directives[0]->target.segments.size(), 2u);
  EXPECT_TRUE(r.cu->bind_directives[0]->target.segments[0].selects.empty());
  EXPECT_EQ(r.cu->bind_directives[0]->target.segments[1].selects.size(), 1u);
}

TEST(BindDirective, BindInstanceListWithBitSelects) {
  auto r = Parse("bind dut : u[0], v[1] chk chk_i(.clk(clk));\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->bind_directives.size(), 1u);
  const auto& instances = r.cu->bind_directives[0]->target_instances;
  ASSERT_EQ(instances.size(), 2u);
  ASSERT_EQ(instances[0].segments.size(), 1u);
  EXPECT_EQ(instances[0].segments[0].selects.size(), 1u);
  ASSERT_EQ(instances[1].segments.size(), 1u);
  EXPECT_EQ(instances[1].segments[0].selects.size(), 1u);
}

TEST(BindDirective, BindTargetWithoutBitSelect) {
  auto r = Parse("bind target_mod checker_mod chk_i(.a(sig));\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->bind_directives.size(), 1u);
  ASSERT_EQ(r.cu->bind_directives[0]->target.segments.size(), 1u);
  EXPECT_TRUE(r.cu->bind_directives[0]->target.segments[0].selects.empty());
}

TEST(BindDirective, ErrorBindMissingTarget) {
  auto r = Parse("bind ;\n");
  EXPECT_TRUE(
      ReportedError(r.diags, "expected identifier, got ';'", 1, "23.11"));
}

TEST(BindDirective, ASystemNameOtherThanRootHeadsNoTarget) {
  auto r = Parse("bind $rot.top.c1 chk c();\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "identifier '$rot' shall not begin with '$'", 1, "5.6"));
}

TEST(BindDirective, TargetInstanceSelectInsideHierarchicalIdentifier) {
  auto r = Parse("bind top.g[0].u chk c();\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->bind_directives.size(), 1u);
  const auto& target = r.cu->bind_directives[0]->target;
  EXPECT_EQ(target.path, "top.g.u");
  ASSERT_EQ(target.segments.size(), 3u);
  EXPECT_EQ(target.segments[0].name, "top");
  EXPECT_TRUE(target.segments[0].selects.empty());
  EXPECT_EQ(target.segments[1].name, "g");
  EXPECT_EQ(target.segments[1].selects.size(), 1u);
  EXPECT_EQ(target.segments[2].name, "u");
  EXPECT_TRUE(target.segments[2].selects.empty());
  EXPECT_TRUE(r.cu->bind_directives[0]->target_instances.empty());
}

TEST(BindDirective, TargetInstanceCarriesEverySelect) {
  auto r = Parse("bind top.u[0][1] chk c();\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->bind_directives.size(), 1u);
  const auto& target = r.cu->bind_directives[0]->target;
  EXPECT_EQ(target.path, "top.u");
  ASSERT_EQ(target.segments.size(), 2u);
  EXPECT_EQ(target.segments[1].selects.size(), 2u);
}

TEST(BindDirective, RootedTargetInstance) {
  auto r = Parse("bind $root.top.c1 chk c();\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->bind_directives.size(), 1u);
  const auto& target = r.cu->bind_directives[0]->target;
  EXPECT_TRUE(target.from_root);
  EXPECT_EQ(target.path, "top.c1");
  ASSERT_EQ(target.segments.size(), 2u);
}

TEST(BindDirective, TargetInstanceListEntrySelectInsideHierarchicalIdentifier) {
  auto r = Parse("bind cpu : top.g[0].u, top.v[1][2] chk c();\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->bind_directives.size(), 1u);
  EXPECT_EQ(r.cu->bind_directives[0]->target.path, "cpu");
  const auto& instances = r.cu->bind_directives[0]->target_instances;
  ASSERT_EQ(instances.size(), 2u);
  EXPECT_EQ(instances[0].path, "top.g.u");
  ASSERT_EQ(instances[0].segments.size(), 3u);
  EXPECT_EQ(instances[0].segments[1].selects.size(), 1u);
  EXPECT_EQ(instances[1].path, "top.v");
  ASSERT_EQ(instances[1].segments.size(), 2u);
  EXPECT_EQ(instances[1].segments[1].selects.size(), 2u);
}

TEST(BindDirective, ErrorHierarchicalTargetScopeIsRejected) {
  auto r = Parse("bind top.dut : u1 chk c();\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "bind target scope is a module or interface identifier", 1,
      "A.1.4"));
  ASSERT_EQ(r.cu->bind_directives.size(), 1u);
  ASSERT_EQ(r.cu->bind_directives[0]->target_instances.size(), 1u);
  EXPECT_EQ(r.cu->bind_directives[0]->target_instances[0].path, "u1");
  EXPECT_NE(r.cu->bind_directives[0]->instantiation, nullptr);
}

TEST(BindDirective, ErrorSelectedTargetScopeIsRejected) {
  auto r = Parse("bind dut[0] : u1 chk c();\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "bind target scope is a module or interface identifier", 1,
      "A.1.4"));
  ASSERT_EQ(r.cu->bind_directives.size(), 1u);
  EXPECT_NE(r.cu->bind_directives[0]->instantiation, nullptr);
}

TEST(BindDirective, ErrorRootedTargetScopeIsRejected) {
  auto r = Parse("bind $root.cpu : top.c1 chk c();\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "bind target scope is a module or interface identifier", 1,
      "A.1.4"));
  ASSERT_EQ(r.cu->bind_directives.size(), 1u);
  EXPECT_NE(r.cu->bind_directives[0]->instantiation, nullptr);
}

TEST(BindDirective, PlainTargetScopeBeforeInstanceListIsAccepted) {
  auto r = Parse("bind cpu : top.c1 chk c();\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->bind_directives.size(), 1u);
  EXPECT_EQ(r.cu->bind_directives[0]->target.path, "cpu");
  EXPECT_FALSE(r.cu->bind_directives[0]->target.from_root);
}

TEST(ModuleCommonItem, ContinuousAssignAndProceduralConstructs) {
  auto r = Parse(
      "module m;\n"
      "  wire w;\n"
      "  assign w = a;\n"
      "  initial x = 0;\n"
      "  final y = 1;\n"
      "  always @(*) z = w;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  const auto& items = r.cu->modules[0]->items;
  EXPECT_TRUE(HasItemOfKind(items, ModuleItemKind::kContAssign));
  EXPECT_TRUE(HasItemOfKind(items, ModuleItemKind::kInitialBlock));
  EXPECT_TRUE(HasItemOfKind(items, ModuleItemKind::kFinalBlock));
  EXPECT_TRUE(HasItemOfKind(items, ModuleItemKind::kAlwaysBlock));
}

TEST(ModuleCommonItem, NetAlias) {
  auto r = Parse(
      "module m;\n"
      "  wire a, b;\n"
      "  alias a = b;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(HasItemOfKind(r.cu->modules[0]->items, ModuleItemKind::kAlias));
}

TEST(ModuleCommonItem, LoopAndConditionalGenerateConstructs) {
  auto r = Parse(
      "module m;\n"
      "  genvar i;\n"
      "  for (i = 0; i < 2; i = i + 1) begin : g end\n"
      "  if (1) begin : c end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  const auto& items = r.cu->modules[0]->items;
  EXPECT_TRUE(HasItemOfKind(items, ModuleItemKind::kGenerateFor));
  EXPECT_TRUE(HasItemOfKind(items, ModuleItemKind::kGenerateIf));
}

TEST(ModuleCommonItem, AssertionItem) {
  auto r = Parse(
      "module m;\n"
      "  assert property (@(posedge clk) a);\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(
      HasItemOfKind(r.cu->modules[0]->items, ModuleItemKind::kAssertProperty));
}

TEST(ModuleOrGenerateItemDecl, ClockingAndDefaultClocking) {
  auto r = Parse(
      "module m;\n"
      "  clocking cb @(posedge clk); endclocking\n"
      "  default clocking cb;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  const auto& items = r.cu->modules[0]->items;
  EXPECT_EQ(CountItemsByKind(items, ModuleItemKind::kClockingBlock), 2u);
  bool saw_default = false;
  for (auto* item : items) {
    if (item->kind == ModuleItemKind::kClockingBlock &&
        item->is_default_clocking) {
      saw_default = true;
    }
  }
  EXPECT_TRUE(saw_default);
}

TEST(ModuleOrGenerateItemDecl, DefaultDisableIff) {
  auto r = Parse(
      "module m;\n"
      "  default disable iff rst;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = FindItemByKind(r.cu->modules[0]->items,
                              ModuleItemKind::kDefaultDisableIff);
  ASSERT_NE(item, nullptr);
  EXPECT_NE(item->init_expr, nullptr);
}

TEST(ModuleOrGenerateItem, ParameterOverrideDefparam) {
  auto r = Parse(
      "module m;\n"
      "  defparam u.p = 4;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(
      HasItemOfKind(r.cu->modules[0]->items, ModuleItemKind::kDefparam));
}

TEST(ModuleOrGenerateItem, GateInstantiation) {
  auto r = Parse(
      "module m;\n"
      "  and g1(o, a, b);\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(
      HasItemOfKind(r.cu->modules[0]->items, ModuleItemKind::kGateInst));
}

TEST(NonPortModuleItem, SpecparamDeclaration) {
  auto r = Parse(
      "module m;\n"
      "  specparam delay = 10;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(
      HasItemOfKind(r.cu->modules[0]->items, ModuleItemKind::kSpecparam));
}

TEST(NonPortModuleItem, NestedModuleDeclaration) {
  auto r = Parse(
      "module outer;\n"
      "  module inner; endmodule\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = FindItemByKind(r.cu->modules[0]->items,
                              ModuleItemKind::kNestedModuleDecl);
  ASSERT_NE(item, nullptr);
  ASSERT_NE(item->nested_module_decl, nullptr);
  EXPECT_EQ(item->nested_module_decl->name, "inner");
}

TEST(ModuleItem, NonAnsiPortDeclarationAndNonPortItem) {
  auto r = Parse(
      "module m(a, b);\n"
      "  input a;\n"
      "  output b;\n"
      "  assign b = a;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* mod = r.cu->modules[0];
  ASSERT_EQ(mod->ports.size(), 2u);
  EXPECT_EQ(mod->ports[0].direction, Direction::kInput);
  EXPECT_EQ(mod->ports[1].direction, Direction::kOutput);
  EXPECT_TRUE(HasItemOfKind(mod->items, ModuleItemKind::kContAssign));
}

TEST(ModuleOrGenerateItem, InstantiationItem) {
  auto r = Parse(
      "module m;\n"
      "  sub u0(.a(x), .b(y));\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(
      HasItemOfKind(r.cu->modules[0]->items, ModuleItemKind::kModuleInst));
}

TEST(ModuleOrGenerateItemDecl, GenvarDeclaration) {
  auto r = Parse(
      "module m;\n"
      "  genvar i;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = FindItemByName(r.cu->modules[0]->items, "i");
  ASSERT_NE(item, nullptr);
  EXPECT_EQ(item->kind, ModuleItemKind::kVarDecl);
}

TEST(ModuleOrGenerateItemDecl, PackageOrGenerateItemDeclaration) {
  auto r = Parse(
      "module m;\n"
      "  parameter P = 4;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(
      HasItemOfKind(r.cu->modules[0]->items, ModuleItemKind::kParamDecl));
}

TEST(NonPortModuleItem, GenerateRegion) {
  auto r = Parse(
      "module m;\n"
      "  generate\n"
      "    if (1) begin : g end\n"
      "  endgenerate\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(
      HasItemOfKind(r.cu->modules[0]->items, ModuleItemKind::kGenerateIf));
}

TEST(NonPortModuleItem, SpecifyBlock) {
  auto r = Parse(
      "module m;\n"
      "  specify\n"
      "  endspecify\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(
      HasItemOfKind(r.cu->modules[0]->items, ModuleItemKind::kSpecifyBlock));
}

TEST(NonPortModuleItem, TimeunitsDeclaration) {
  auto r = Parse(
      "module m;\n"
      "  timeunit 1ns;\n"
      "  timeprecision 1ps;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(r.cu->modules[0]->has_timeunit);
  EXPECT_TRUE(r.cu->modules[0]->has_timeprecision);
}

TEST(NonPortModuleItem, AttributeBeforeAnItemThatTakesNoneRejected) {
  auto r = Parse(
      "module m;\n"
      "  (* a *) generate endgenerate\n"
      "  (* b *) specify endspecify\n"
      "  (* c *) timeunit 1ns;\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "a generate region takes no attribute instance", 2, "A.1.4"));
  EXPECT_TRUE(ReportedError(
      r.diags, "a specify block takes no attribute instance", 3, "A.1.4"));
  EXPECT_TRUE(ReportedError(r.diags,
                            "a timeunits declaration takes no attribute "
                            "instance",
                            4, "A.1.4"));
}

TEST(ModuleOrGenerateItem, AttributeBeforeACommonItemAccepted) {
  auto r = Parse(
      "module m;\n"
      "  (* a *) if (1) begin : g end\n"
      "  (* b *) $info(\"x\");\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(NonPortModuleItem, NestedProgramAndInterfaceDeclaration) {
  auto r = Parse(
      "module m;\n"
      "  program prg; endprogram\n"
      "  interface ifc; endinterface\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  bool saw_program = false, saw_interface = false;
  for (auto* item : r.cu->modules[0]->items) {
    if (item->kind != ModuleItemKind::kNestedModuleDecl) continue;
    if (!item->nested_module_decl) continue;
    if (item->nested_module_decl->decl_kind == ModuleDeclKind::kProgram)
      saw_program = true;
    if (item->nested_module_decl->decl_kind == ModuleDeclKind::kInterface)
      saw_interface = true;
  }
  EXPECT_TRUE(saw_program);
  EXPECT_TRUE(saw_interface);
}

TEST(NonPortModuleItem, NestedExternInterfaceAndProgramDeclaration) {
  auto r = Parse(
      "module m;\n"
      "  extern interface i(input logic a);\n"
      "  extern program p(input logic b);\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  const auto& items = r.cu->modules[0]->items;
  ASSERT_EQ(items.size(), 2u);
  ASSERT_EQ(items[0]->kind, ModuleItemKind::kNestedModuleDecl);
  EXPECT_TRUE(items[0]->nested_module_decl->is_extern);
  EXPECT_EQ(items[0]->nested_module_decl->decl_kind,
            ModuleDeclKind::kInterface);
  EXPECT_EQ(items[0]->nested_module_decl->name, "i");
  ASSERT_EQ(items[1]->kind, ModuleItemKind::kNestedModuleDecl);
  EXPECT_TRUE(items[1]->nested_module_decl->is_extern);
  EXPECT_EQ(items[1]->nested_module_decl->decl_kind, ModuleDeclKind::kProgram);
  EXPECT_EQ(items[1]->nested_module_decl->ports.size(), 1u);
}

TEST(ElaborationSeverityTask, SeverityTaskMissingSemicolonRejected) {
  auto r = Parse(
      "module m;\n"
      "  $info(\"x\")\n"
      "endmodule\n");
  EXPECT_TRUE(
      ReportedError(r.diags, "expected ';', got 'endmodule'", 3, "20.10.1"));
}

TEST(ElaborationSeverityTask, SeverityTaskInsideAnExpressionRejected) {
  EXPECT_TRUE(ReportedError(Parse("module m;\n"
                                  "  $info(\"x\") + 1;\n"
                                  "endmodule\n")
                                .diags,
                            "expected ';'", 2, "20.10.1"));
  for (const char* item : {"$info[0];", "$info(\"x\")[0];"}) {
    EXPECT_TRUE(ReportedError(
        Parse(std::string("module m;\n  ") + item + "\nendmodule\n").diags,
        "a severity task's name is followed by its argument list or by a "
        "semicolon",
        2, "A.1.4"))
        << item;
  }
  EXPECT_FALSE(Parse("module m;\n"
                     "  $info(\"x\");\n"
                     "  $info();\n"
                     "endmodule\n")
                   .has_errors);
}

TEST(ElaborationSeverityTask, SeverityTaskOutsideAnyDesignElementRejected) {
  for (const char* item :
       {"$fatal(0, \"x\");", "$error(\"x\");", "$warning(\"x\");", "$info;"}) {
    EXPECT_TRUE(
        ReportedError(Parse(std::string("module a;\n  ") + item +
                            "\nendmodule\n" + item + "\nmodule b; endmodule\n")
                          .diags,
                      "expected top-level declaration", 4, "3.12.1"))
        << item;
    EXPECT_FALSE(
        Parse(std::string("module a;\n  ") + item + "\nendmodule\n").has_errors)
        << item;
  }
}

TEST(ModuleOrGenerateItem, ParameterOverrideMissingSemicolonRejected) {
  auto r = Parse(
      "module m;\n"
      "  defparam u.p = 4\n"
      "endmodule\n");
  EXPECT_TRUE(
      ReportedError(r.diags, "expected ';', got 'endmodule'", 3, "23.10.1"));
}

TEST(ModuleOrGenerateItemDecl, DefaultDisableMissingIffRejected) {
  auto r = Parse(
      "module m;\n"
      "  default disable rst;\n"
      "endmodule\n");
  EXPECT_TRUE(
      ReportedError(r.diags, "expected 'iff', got identifier", 2, "16.15"));
}

}  // namespace
