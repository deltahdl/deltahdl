#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(ModuleInstanceParameterValueAssignment,
     FunctionLocalParameterIsNotOverridableByInstanceAssignment) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child #(parameter int W = 4)();\n"
      "  function automatic int g();\n"
      "    parameter int INNER = 10;\n"
      "    return INNER;\n"
      "  endfunction\n"
      "endmodule\n"
      "module top;\n"
      "  child #(8) u0();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* u0 = design->top_modules[0]->children[0].resolved;
  ASSERT_NE(u0, nullptr);
  ASSERT_EQ(u0->params.size(), 1u);
  EXPECT_EQ(u0->params[0].name, "W");
  EXPECT_EQ(u0->params[0].resolved_value, 8);
}

TEST(ModuleInstanceParameterValueAssignment,
     TaskLocalParameterIsNotOverridableByInstanceAssignment) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child #(parameter int W = 4)();\n"
      "  task automatic t();\n"
      "    parameter int INNER = 10;\n"
      "  endtask\n"
      "endmodule\n"
      "module top;\n"
      "  child #(.W(8)) u0();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* u0 = design->top_modules[0]->children[0].resolved;
  ASSERT_NE(u0, nullptr);
  ASSERT_EQ(u0->params.size(), 1u);
  EXPECT_EQ(u0->params[0].name, "W");
  EXPECT_EQ(u0->params[0].resolved_value, 8);
}

TEST(ModuleInstanceParameterValueAssignment,
     NamedAssignmentCannotTargetTaskLocalParameter) {
  ElabFixture f;
  ElaborateSrc(
      "module child #(parameter int W = 4)();\n"
      "  task automatic t();\n"
      "    parameter int INNER = 10;\n"
      "  endtask\n"
      "endmodule\n"
      "module top;\n"
      "  child #(.INNER(9)) u0();\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "module 'child' has no parameter 'INNER'", 7,
                            "23.10.2.2"));
}

TEST(ModuleInstanceParameterValueAssignment,
     NestedParameterDoesNotEnlargeOrderedAssignmentSurface) {
  ElabFixture f;
  ElaborateSrc(
      "module child #(parameter int W = 4)();\n"
      "  function automatic int g();\n"
      "    parameter int INNER = 10;\n"
      "    return INNER;\n"
      "  endfunction\n"
      "endmodule\n"
      "module top;\n"
      "  child #(8, 9) u0();\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "too many positional parameter overrides for module 'child'", 8,
      "23.10.2.1"));
}

TEST(ModuleInstanceParameterValueAssignment,
     NamedAssignmentCannotTargetFunctionLocalParameter) {
  ElabFixture f;
  ElaborateSrc(
      "module child #(parameter int W = 4)();\n"
      "  function automatic int g();\n"
      "    parameter int INNER = 10;\n"
      "    return INNER;\n"
      "  endfunction\n"
      "endmodule\n"
      "module top;\n"
      "  child #(.INNER(9)) u0();\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "module 'child' has no parameter 'INNER'", 8,
                            "23.10.2.2"));
}

TEST(ModuleInstanceParameterValueAssignment,
     NamedBlockLocalParameterIsNotOverridableByInstanceAssignment) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child #(parameter int W = 4)();\n"
      "  initial begin : blk\n"
      "    parameter int INNER = 10;\n"
      "  end\n"
      "endmodule\n"
      "module top;\n"
      "  child #(8) u0();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* u0 = design->top_modules[0]->children[0].resolved;
  ASSERT_NE(u0, nullptr);
  ASSERT_EQ(u0->params.size(), 1u);
  EXPECT_EQ(u0->params[0].name, "W");
  EXPECT_EQ(u0->params[0].resolved_value, 8);
}

TEST(ModuleInstanceParameterValueAssignment,
     NamedAssignmentCannotTargetNamedBlockLocalParameter) {
  ElabFixture f;
  ElaborateSrc(
      "module child #(parameter int W = 4)();\n"
      "  initial begin : blk\n"
      "    parameter int INNER = 10;\n"
      "  end\n"
      "endmodule\n"
      "module top;\n"
      "  child #(.INNER(9)) u0();\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "module 'child' has no parameter 'INNER'", 7,
                            "23.10.2.2"));
}

TEST(ModuleInstanceParameterValueAssignment,
     RedefiningSourceParameterUpdatesDependentParameter) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child #(parameter int BASE = 2,\n"
      "               parameter int DERIVED = BASE * 10)();\n"
      "endmodule\n"
      "module top;\n"
      "  child #(.BASE(5)) u0();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* u0 = design->top_modules[0]->children[0].resolved;
  ASSERT_NE(u0, nullptr);
  ASSERT_EQ(u0->params.size(), 2u);
  EXPECT_EQ(u0->params[0].name, "BASE");
  EXPECT_EQ(u0->params[0].resolved_value, 5);
  EXPECT_EQ(u0->params[1].name, "DERIVED");
  EXPECT_EQ(u0->params[1].resolved_value, 50);
}

TEST(ModuleInstanceParameterValueAssignment,
     StringParameterOverrideReplacesEveryCharacter) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child #(parameter string NAME = \"unset\") ();\n"
      "endmodule\n"
      "module top;\n"
      "  child #(.NAME(\"configured\")) u0();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* u0 = design->top_modules[0]->children[0].resolved;
  ASSERT_NE(u0, nullptr);
  ASSERT_EQ(u0->params.size(), 1u);
  EXPECT_EQ(u0->params[0].name, "NAME");
  EXPECT_TRUE(u0->params[0].is_string_value);
  EXPECT_EQ(u0->params[0].resolved_string, "configured");
}

TEST(ModuleInstanceParameterValueAssignment,
     LenOfAnOverriddenStringParameterFoldsToTheOverridesCharacterCount) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child #(parameter string NAME = \"unset\") ();\n"
      "  localparam int N = NAME.len();\n"
      "endmodule\n"
      "module top;\n"
      "  child #(.NAME(\"configured\")) u0();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  auto* u0 = design->top_modules[0]->children[0].resolved;
  ASSERT_NE(u0, nullptr);
  const RtlirParamDecl* n = nullptr;
  for (const auto& param : u0->params) {
    if (param.name == "N") n = &param;
  }
  ASSERT_NE(n, nullptr);
  EXPECT_TRUE(n->is_resolved);
  EXPECT_EQ(n->resolved_value, 10);
}

int64_t ChildParam(const RtlirDesign* design, std::string_view name) {
  if (design == nullptr || design->top_modules.empty() ||
      design->top_modules[0]->children.empty()) {
    return -1;
  }
  const auto* child = design->top_modules[0]->children[0].resolved;
  if (child == nullptr) return -1;
  for (const auto& param : child->params) {
    if (param.name == name && param.is_resolved) return param.resolved_value;
  }
  return -1;
}

TEST(ModuleInstanceParameterValueAssignment, ElementOfAParameterArray) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child #(parameter W = 8) (); endmodule\n"
      "module top;\n"
      "  parameter int PARR[3] = '{10, 20, 30};\n"
      "  child #(.W(PARR[2])) u0();\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ChildParam(design, "W"), 30);
}

TEST(ModuleInstanceParameterValueAssignment, ElementOfARangedParameterArray) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child #(parameter W = 8) (); endmodule\n"
      "module top;\n"
      "  parameter int PARR[1:3] = '{10, 20, 30};\n"
      "  child #(.W(PARR[1])) u0();\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ChildParam(design, "W"), 10);
}

constexpr std::string_view kWideValue = "96'h1_0000_0003_0000_0005";

constexpr std::string_view kUpperWords =
    "  localparam int H = P[95:64], M = P[47:32], S = $bits(P);\n";

int64_t ParamOfChild(const RtlirModule& parent, std::string_view name) {
  for (const RtlirParamDecl& param : parent.children[0].resolved->params) {
    if (param.name == name) return param.resolved_value;
  }
  return -1;
}

std::vector<int64_t> UpperWordsOfP(const std::string& child,
                                   std::string_view instance) {
  ElabFixture f;
  const RtlirDesign* design =
      ElaborateSrc(std::format("{}module top;\n"
                               "  localparam logic [95:0] PP = {};\n"
                               "  {}\n"
                               "endmodule\n",
                               child, kWideValue, instance),
                   f, "top");
  if (design == nullptr || f.has_errors) return {};
  const RtlirModule* parent = design->top_modules[0];
  if (instance.starts_with("b ")) parent = parent->children[0].resolved;
  return {ParamOfChild(*parent, "H"), ParamOfChild(*parent, "M"),
          ParamOfChild(*parent, "S")};
}

TEST(ModuleInstanceParameterValueAssignment,
     AValueNamingTheParentsConstantKeepsEveryBit) {
  const std::vector<int64_t> kWhole = {1, 3, 96};
  for (std::string_view declared :
       {"parameter logic [95:0] P = 0", "parameter P = 96'h0",
        "parameter [95:0] P = 0", "parameter t96 P = 0"}) {
    const std::string kInBody = std::format(
        "typedef logic [95:0] t96;\nmodule c;\n  {};\n{}endmodule\n", declared,
        kUpperWords);
    const std::string kInHeader =
        std::format("typedef logic [95:0] t96;\nmodule c #({});\n{}endmodule\n",
                    declared, kUpperWords);
    for (const std::string& child : {kInBody, kInHeader}) {
      for (std::string_view instance :
           {"c #(.P(PP)) u();", "c #(PP) u();", "c #(.P(PP | 96'h0)) u();",
            "c #(.P({PP[95:48], PP[47:0]})) u();"}) {
        EXPECT_EQ(UpperWordsOfP(child, instance), kWhole) << child << instance;
      }
    }
  }
}

TEST(ModuleInstanceParameterValueAssignment,
     AValueIsReadWhereTheInstanceStands) {
  const std::vector<int64_t> kWhole = {1, 3, 96};
  const std::string kChild = std::format(
      "module c;\n"
      "  localparam logic [95:0] PP = 96'h7_0000_0007_0000_0007;\n"
      "  parameter int W = 8;\n"
      "  parameter logic [W-1:0] P = 0;\n{}endmodule\n",
      kUpperWords);
  EXPECT_EQ(UpperWordsOfP(kChild, "c #(.P(PP), .W(96)) u();"), kWhole);
  EXPECT_EQ(UpperWordsOfP(kChild, "c #(96, PP) u();"), kWhole);
  const std::string kBetween = kChild +
                               "module b;\n"
                               "  parameter logic [95:0] Q = 0;\n"
                               "  c #(.W(96), .P(Q)) u();\n"
                               "endmodule\n";
  EXPECT_EQ(UpperWordsOfP(kBetween, "b #(.Q(PP)) v();"), kWhole);
}

TEST(ModuleInstanceParameterValueAssignment,
     AValueIsSizedByTheParameterItIsGivenTo) {
  for (std::string_view child :
       {"module c;\n  parameter logic [31:0] P = 0;\nendmodule\n",
        "module c;\n  localparam logic [15:0] PP = 16'h0007;\n"
        "  parameter logic [31:0] P = 0;\nendmodule\n",
        "module c #(parameter logic [31:0] P = 0);\nendmodule\n"}) {
    ElabFixture f;
    const RtlirDesign* design =
        ElaborateSrc(std::format("{}module top;\n"
                                 "  localparam logic [15:0] PP = 16'hff05;\n"
                                 "  c #(.P(PP + 16'h00ff)) u();\n"
                                 "endmodule\n",
                                 child),
                     f, "top");
    ASSERT_NE(design, nullptr);
    EXPECT_FALSE(f.has_errors);
    EXPECT_EQ(ParamOfChild(*design->top_modules[0], "P"), 0x10004) << child;
  }
}

}  // namespace
