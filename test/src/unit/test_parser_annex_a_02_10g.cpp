#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <initializer_list>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_parser.h"
#include "helpers_parser_verify.h"
#include "helpers_reported_error.h"
#include "lexer/token.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

using namespace delta;

namespace {

constexpr const char* kNotAdmitted = "is not one the grammar admits";

TEST(AssertionVariableDeclParsing, VarAndScopedTypesDeclareSequenceLocals) {
  auto r = Parse(
      "package P;\n"
      "  typedef logic [7:0] word_t;\n"
      "endpackage\n"
      "class C #(int W = 8);\n"
      "  typedef logic [W-1:0] t;\n"
      "endclass\n"
      "module m(input logic clk, a, b);\n"
      "  typedef logic [3:0] nib_t;\n"
      "  sequence s;\n"
      "    var int n;\n"
      "    var v;\n"
      "    var signed [3:0] sv;\n"
      "    var nib_t vn;\n"
      "    P::word_t w;\n"
      "    P::word_t [1:0] pw;\n"
      "    C#(4)::t c;\n"
      "    @(posedge clk) a ##1 b;\n"
      "  endsequence\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = FindItemByKind(r, ModuleItemKind::kSequenceDecl);
  ASSERT_NE(item, nullptr);
  const std::vector<std::string_view> kNames = {"n", "v",  "sv", "vn",
                                                "w", "pw", "c"};
  EXPECT_EQ(item->prop_seq_assert_vars, kNames);
  const auto& locals = item->seq_linear.locals;
  ASSERT_EQ(locals.size(), kNames.size());
  EXPECT_EQ(locals[0].type_kw, TokenKind::kKwInt);
  EXPECT_EQ(locals[1].type_kw, TokenKind::kKwLogic);
  EXPECT_EQ(locals[2].type_kw, TokenKind::kKwLogic);
  EXPECT_EQ(locals[2].signing, TokenKind::kKwSigned);
  EXPECT_EQ(locals[3].named_type.type_name, "nib_t");
  EXPECT_EQ(locals[4].named_type.type_name, "word_t");
  EXPECT_EQ(locals[4].named_type.scope_name, "P");
  EXPECT_EQ(locals[5].packed_dims.size(), 1u);
  EXPECT_EQ(locals[6].named_type.scope_name, "C");
}

TEST(AssertionVariableDeclParsing, VarAndScopedTypesDeclarePropertyLocals) {
  auto r = Parse(
      "package P;\n"
      "  typedef logic [7:0] word_t;\n"
      "  parameter logic K = 1;\n"
      "endpackage\n"
      "module m(input logic clk, a);\n"
      "  property q;\n"
      "    var logic [3:0] k;\n"
      "    P::word_t w;\n"
      "    @(posedge clk) a;\n"
      "  endproperty\n"
      "  sequence s;\n"
      "    P::K ##1 a;\n"
      "  endsequence\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* property = FindItemByKind(r, ModuleItemKind::kPropertyDecl);
  ASSERT_NE(property, nullptr);
  const std::vector<std::string_view> kNames = {"k", "w"};
  EXPECT_EQ(property->prop_seq_assert_vars, kNames);
  auto* sequence = FindItemByKind(r, ModuleItemKind::kSequenceDecl);
  ASSERT_NE(sequence, nullptr);
  EXPECT_TRUE(sequence->prop_seq_assert_vars.empty());
}

TEST(AssertionVariableDeclParsing, ChandleAfterVarIsReported) {
  auto r = Parse(
      "module m(input logic clk, a);\n"
      "  sequence s;\n"
      "    var chandle h;\n"
      "    @(posedge clk) a;\n"
      "  endsequence\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "an assertion variable may not be declared of type chandle", 3,
      "16.10"));
}

TEST(AssertionVariableDeclParsing, ATruncatedTypeEndsTheDeclaration) {
  auto scope = Parse(
      "module m;\n"
      "  sequence s;\n"
      "    P::;\n"
      "  endsequence\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(scope.diags, kNotAdmitted, 3, "A.2.10"));
  auto dimension = Parse(
      "module m;\n"
      "  sequence s;\n"
      "    int [3");
  EXPECT_TRUE(ReportedError(dimension.diags, kNotAdmitted, 3, "A.2.10"));
}

void ExpectPortItemsHeldToTheirShape(const char* port, const char* end) {
  SCOPED_TRACE(port);
  const std::string kPort = port;
  auto r = Parse("module m(input logic a, b);\n  " + kPort +
                 " p1(int, b);\n    b;\n  " + end + "\n  " + kPort +
                 " p2(int x y);\n    x;\n  " + end + "\n  " + kPort +
                 " p3(a, );\n    a;\n  " + end + "\n  " + kPort +
                 " p4();\n    a;\n  " + end + "\n  " + kPort +
                 " p5(int x [2][3], y = 1);\n    x == y;\n  " + end + "\n  " +
                 kPort + " p6((a));\n    a;\n  " + end + "\nendmodule\n");
  const std::string kNoFormal =
      kPort + " port item names a formal_port_identifier";
  const std::string kStray = kPort +
                             " port item takes only variable dimensions and "
                             "a default after its formal";
  EXPECT_TRUE(ReportedError(r.diags, kNoFormal, 2, "A.2.10"));
  EXPECT_TRUE(ReportedError(r.diags, kStray, 5, "A.2.10"));
  EXPECT_TRUE(ReportedError(r.diags, kNoFormal, 8, "A.2.10"));
  EXPECT_TRUE(ReportedError(r.diags, kNoFormal, 17, "A.2.10"));
  for (uint32_t line : {11u, 14u}) {
    EXPECT_FALSE(ReportedError(r.diags, kNoFormal, line, "A.2.10"));
    EXPECT_FALSE(ReportedError(r.diags, kStray, line, "A.2.10"));
  }
}

TEST(AssertionPortItemParsing, PropertyPortItemsAreHeldToTheirShape) {
  ExpectPortItemsHeldToTheirShape("property", "endproperty");
}

TEST(AssertionPortItemParsing, SequencePortItemsAreHeldToTheirShape) {
  ExpectPortItemsHeldToTheirShape("sequence", "endsequence");
}

void ExpectAttributesReadPast(const char* port, const char* end,
                              ModuleItemKind kind) {
  SCOPED_TRACE(port);
  auto r = Parse(std::string("module m(input logic a);\n  ") + port +
                 " q((* keep *) int x, (* mark = 1, tag *) y);\n    x == y;\n"
                 "  " +
                 end + "\nendmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = FindItemByKind(r, kind);
  ASSERT_NE(item, nullptr);
  const std::vector<std::string_view> kFormals = {"x", "y"};
  EXPECT_EQ(item->prop_formals, kFormals);
  auto truncated = Parse(std::string("module m;\n  ") + port + " q((* keep");
  EXPECT_TRUE(ReportedError(truncated.diags, kNotAdmitted, 2, "A.2.10"));
}

TEST(AssertionPortItemParsing, PropertyPortAttributesAreReadPast) {
  ExpectAttributesReadPast("property", "endproperty",
                           ModuleItemKind::kPropertyDecl);
}

TEST(AssertionPortItemParsing, SequencePortAttributesAreReadPast) {
  ExpectAttributesReadPast("sequence", "endsequence",
                           ModuleItemKind::kSequenceDecl);
}

TEST(InstanceArgumentListParsing, APositionalActualAfterANamedOneIsReported) {
  const char* const kSpecs[] = {
      "p(.x(a ##1 b),\nc)", "s(.x(a),\nb) ##1 c",   "p(.x(a ##1 b),\n)",
      "s(.x(a),\n) ##1 c",  "p(.x(\n.y(a ##1 b)))",
  };
  for (const char* spec : kSpecs) {
    SCOPED_TRACE(spec);
    auto r = Parse(std::string("module m(input logic clk, a, b, c);\n"
                               "  assert property (@(posedge clk) ") +
                   spec + ");\nendmodule\n");
    EXPECT_TRUE(ReportedError(r.diags, kNotAdmitted, 3, "A.2.10"));
  }
}

TEST(InstanceArgumentListParsing, ListsTheProductionsWriteAreAccepted) {
  auto r = Parse(
      "module m(input logic clk, a, b, c);\n"
      "  assert property (@(posedge clk) p(.x(a ##1 b), .y(c)));\n"
      "  assert property (@(posedge clk) p(, a ##1 b) ##1 q(a ##1 b, )\n"
      "                   ##1 r(.x(), .y(a ##1 b)) ##1 t(a ##1 b, .y(c))\n"
      "                   ##1 (b, $display(\"m\")));\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(CoverSequenceParsing, APropertyOperatorInTheSpecIsReported) {
  auto r = Parse(
      "module m(input logic clk, a, b);\n"
      "  cover sequence (@(posedge clk) a |-> b);\n"
      "  cover sequence (@(posedge clk) not a);\n"
      "  cover sequence (@(posedge clk) strong(a ##1 b));\n"
      "  initial cover sequence (@(posedge clk) a until b);\n"
      "  cover sequence (@(posedge clk) disable iff (b) a ##1 b);\n"
      "  initial cover sequence (@(posedge clk) a ##[1:2] b);\n"
      "endmodule\n");
  for (uint32_t line : {2u, 3u, 4u, 5u}) {
    EXPECT_TRUE(ReportedError(r.diags, kNotAdmitted, line, "A.2.10"));
  }
  for (uint32_t line : {6u, 7u}) {
    EXPECT_FALSE(ReportedError(r.diags, kNotAdmitted, line, "A.2.10"));
  }
}

TEST(DeclarationBodyGrammar, ASequenceBodyIsHeldToSequenceExpr) {
  auto r = Parse(
      "module m(input logic clk, a, b);\n"
      "  sequence s1;\n    a |-> b;\n  endsequence\n"
      "  sequence s2;\n    a ##1;\n  endsequence\n"
      "  sequence s3;\n    a ##1 b a;\n  endsequence\n"
      "  sequence s4;\n    disable iff (b) a;\n  endsequence\n"
      "  sequence s5;\n  endsequence\n"
      "  sequence s6;\n    @(posedge clk) a ##1 b;\n  endsequence\n"
      "  sequence s7;\n    a ##1 b\n  endsequence\n"
      "  sequence s8;\n    int x;\n    (a, x = 1) ##1 b;\n  endsequence\n"
      "endmodule\n");
  for (uint32_t line : {3u, 6u, 9u, 12u, 15u}) {
    EXPECT_TRUE(ReportedError(r.diags, kNotAdmitted, line, "A.2.10"));
  }
  for (uint32_t line : {17u, 20u, 21u, 24u}) {
    EXPECT_FALSE(ReportedError(r.diags, kNotAdmitted, line, "A.2.10"));
  }
}

TEST(DeclarationBodyGrammar, APropertyBodyIsHeldToPropertySpec) {
  auto r = Parse(
      "module m(input logic clk, a, b);\n"
      "  property p1;\n    @(posedge clk) a |->;\n  endproperty\n"
      "  property p2;\n    (a |-> b) |-> a;\n  endproperty\n"
      "  property p3;\n    a b;\n  endproperty\n"
      "  property p4;\n  endproperty\n"
      "  property p5;\n    @(posedge clk) disable iff (b) a |=> b;\n"
      "  endproperty\n"
      "  property p6;\n    case (a) 1'b1: b; default: a; endcase\n"
      "  endproperty\n"
      "  property p7;\n    if (a) b else a\n  endproperty\n"
      "endmodule\n");
  for (uint32_t line : {3u, 9u, 12u}) {
    EXPECT_TRUE(ReportedError(r.diags, kNotAdmitted, line, "A.2.10"));
  }
  EXPECT_TRUE(ReportedError(
      r.diags, "a property stands where the grammar admits only a sequence", 6,
      "A.2.10"));
  for (uint32_t line : {14u, 17u, 20u}) {
    EXPECT_FALSE(ReportedError(r.diags, kNotAdmitted, line, "A.2.10"));
  }
}

TEST(CoverStatementParsing, AnElseArmInProceduralCodeIsReported) {
  auto r = Parse(
      "module m(input logic clk, a);\n"
      "  initial begin\n"
      "    cover property (@(posedge clk) a) $display(\"hit\"); else $stop;\n"
      "    cover sequence (@(posedge clk) a) else $stop;\n"
      "    assert property (@(posedge clk) a) $display(\"hit\"); else $stop;\n"
      "  end\n"
      "endmodule\n");
  for (uint32_t line : {3u, 4u}) {
    EXPECT_TRUE(ReportedError(r.diags,
                              "cover has no fail statement; the else arm "
                              "belongs to assert and assume",
                              line, "16.14.3"));
  }
  EXPECT_EQ(r.diags.size(), 2u);
}

TEST(PropertyInstanceSpecParsing, APackageScopedInstanceStandsAlone) {
  auto r = Parse(
      "package pk;\n"
      "  bit clk;\n"
      "  sequence s(a); @(posedge clk) a; endsequence\n"
      "  property q(a); @(posedge clk) a; endproperty\n"
      "  property q0; @(posedge clk) 1; endproperty\n"
      "endpackage\n"
      "module m;\n"
      "  logic a, x;\n"
      "  property r; pk::q(a); endproperty\n"
      "  assert property (pk::q(a));\n"
      "  assert property (pk::q(a)) else $error;\n"
      "  assert property (pk::s(a));\n"
      "  assume property (pk::q(a));\n"
      "  cover property (pk::q(a));\n"
      "  cover sequence (pk::s(a));\n"
      "  restrict property (pk::q(a));\n"
      "  assert property (pk::q0);\n"
      "  assert property (pk::q(.a(x)));\n"
      "  assert property (pk::q(a) and pk::q(a));\n"
      "  assert property (@(posedge a) pk::q(a));\n"
      "  initial expect (pk::q(a));\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->modules.size(), 1u);
  std::vector<std::string_view> names;
  for (const ModuleItem* item : r.cu->modules[0]->items) {
    switch (item->kind) {
      case ModuleItemKind::kAssertProperty:
      case ModuleItemKind::kAssumeProperty:
      case ModuleItemKind::kCoverProperty:
      case ModuleItemKind::kCoverSequence:
      case ModuleItemKind::kRestrictProperty:
        names.push_back(item->prop_instance_name);
        break;
      default:
        break;
    }
  }
  EXPECT_EQ(names, (std::vector<std::string_view>{
                       "pk::q", "pk::q", "pk::s", "pk::q", "pk::q", "pk::s",
                       "pk::q", "pk::q0", "pk::q", "", ""}));
}

TEST(CoverStatementParsing, DISABLED_AnElseArmOnAModuleItemCoverIsReported) {
  auto r = Parse(
      "module m(input logic clk, a);\n"
      "  cover property (@(posedge clk) a) $display(\"y\"); else $stop;\n"
      "  cover sequence (@(posedge clk) a) $display(\"y\"); else $stop;\n"
      "  assert property (@(posedge clk) a) $display(\"y\"); else $stop;\n"
      "endmodule\n");
  for (uint32_t line : {2u, 3u}) {
    EXPECT_TRUE(ReportedError(r.diags,
                              "cover has no fail statement; the else arm "
                              "belongs to assert and assume",
                              line, "16.14.3"));
  }
  EXPECT_EQ(r.diags.size(), 2u);
}

void ExpectBodiesNotAdmitted(const std::string& kind, const std::string& rest,
                             std::initializer_list<const char*> bodies) {
  for (const char* body : bodies) {
    auto r =
        Parse(std::format("module m(input logic clk, a, b);\n  {} s;\n    {}{}",
                          kind, body, rest));
    EXPECT_TRUE(ReportedError(r.diags, kNotAdmitted, 3, "A.2.10")) << body;
  }
}

TEST(DeclarationBodyGrammar, ASequenceIsReportedWhereverItBreaks) {
  ExpectBodiesNotAdmitted(
      "sequence", "\n  endsequence\nendmodule\n",
      {"(a and );", "(a and b, 3);", "(a and b)[*1 2];", "(##1);",
       "a throughout ;", "##1 @(posedge clk b) a;", "a within b ##;",
       "a within ;", "a intersect b ##;", "a intersect ;", "a and ;", "a or ;",
       "first_match(;"});
}

TEST(DeclarationBodyGrammar, ASequenceCutOffByTheEndOfTheTextIsReported) {
  ExpectBodiesNotAdmitted("sequence", "",
                          {"t(a", "(a ##1 b", "a ##(1", "t(a, (b)", "int v = 1",
                           "int v = a[1", "int v = a)"});
}

TEST(DeclarationBodyGrammar, APropertyIsReportedWhereverItBreaks) {
  ExpectBodiesNotAdmitted("property", "\n  endproperty\nendmodule\n",
                          {"not [1] a;", "a s_until [1] b;"});
  ExpectBodiesNotAdmitted("property", "", {"q(a, b", "q(a, (b)"});
}

TEST(AssertionPortItemParsing, ADefaultWithoutItsFormalIsReported) {
  for (const char* value : {"1", "a", "$inferred_clock", "$inferred_disable"}) {
    for (const std::string kPort : {"property", "sequence"}) {
      auto r =
          Parse(std::format("module m(input logic a);\n"
                            "  {0} p(= {1});\n"
                            "    a;\n"
                            "  end{0}\n"
                            "endmodule\n",
                            kPort, value));
      EXPECT_TRUE(ReportedError(
          r.diags, kPort + " port item names a formal_port_identifier", 2,
          "A.2.10"))
          << kPort << " " << value;
    }
  }
}

TEST(AssertionPortItemParsing, APortListCutOffByTheEndOfTheTextIsReported) {
  for (const char* ports : {"x = $rose(a) b", "x = a b", "local local int x"}) {
    for (const std::string kPort : {"property", "sequence"}) {
      auto r = Parse("module m(input logic a, b);\n  " + kPort + " p(" + ports);
      EXPECT_TRUE(ReportedError(r.diags, kNotAdmitted, 2, "A.2.10"))
          << kPort << " " << ports;
    }
  }
}

TEST(AssertionPortItemParsing, AnEscapedFormalIsNamedWithoutItsBackslash) {
  auto r = Parse(
      "module m(input logic a);\n"
      "  property p(\\a+b , x);\n    \\a+b |-> x;\n  endproperty\n"
      "  sequence s(\\a+b , x);\n    \\a+b ##1 x;\n  endsequence\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  const std::vector<std::string_view> kFormals = {"a+b", "x"};
  for (auto kind :
       {ModuleItemKind::kPropertyDecl, ModuleItemKind::kSequenceDecl}) {
    auto* item = FindItemByKind(r, kind);
    ASSERT_NE(item, nullptr);
    EXPECT_EQ(item->prop_formals, kFormals);
  }
}

TEST(AssertionVariableDeclParsing, ABracedInitialValueKeepsItsCommas) {
  auto r = Parse(
      "module m(input logic clk, a, b);\n"
      "  sequence s;\n"
      "    bit [1:0] v = {a, b}, w;\n"
      "    @(posedge clk) a ##1 b;\n"
      "  endsequence\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = FindItemByKind(r, ModuleItemKind::kSequenceDecl);
  ASSERT_NE(item, nullptr);
  EXPECT_EQ(item->prop_seq_assert_vars,
            (std::vector<std::string_view>{"v", "w"}));
}

TEST(AssertionVariableDeclParsing,
     DISABLED_TextThatIsNoPartOfTheListOfNamesIsReported) {
  for (const char* names :
       {"v = a)", "v = a]", "v = a}", "v = a b", "v w", "v, , w", "3"}) {
    for (const std::string kDecl : {"property", "sequence"}) {
      auto r =
          Parse(std::format("module m(input logic a, b);\n"
                            "  {0} d;\n"
                            "    bit {1};\n"
                            "    a;\n"
                            "  end{0}\n"
                            "endmodule\n",
                            kDecl, names));
      EXPECT_TRUE(ReportedError(r.diags, kNotAdmitted, 3, "A.2.10"))
          << kDecl << " " << names;
    }
  }
}

TEST(AssertionPortItemParsing, DISABLED_ASecondLocalInOnePortItemIsReported) {
  for (const std::string kPort : {"property", "sequence"}) {
    auto r =
        Parse(std::format("module m;\n"
                          "  {0} d(local local int x);\n"
                          "    x == 1;\n"
                          "  end{0}\n"
                          "endmodule\n",
                          kPort));
    EXPECT_TRUE(ReportedError(r.diags, kPort + " port item", 2, "A.2.10"));
  }
}

TEST(PropertyInstanceSpecParsing, AnArgumentListAfterASelectIsReported) {
  auto r = Parse(
      "module m(input logic [1:0] a, input logic x);\n"
      "  assert property (a[0](x));\n"
      "endmodule\n");
  EXPECT_TRUE(ErrorOnLine(r.diags, 2));
}

}  // namespace
