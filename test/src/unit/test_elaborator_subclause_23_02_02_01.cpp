#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "common/diagnostic.h"
#include "common/types.h"
#include "elaborator/elaborator_helpers.h"
#include "fixture_elaborator.h"
#include "helpers_designs_reported.h"
#include "helpers_reported_error.h"

namespace {

TEST(NonAnsiStylePortDeclarations, BasicInputOutputElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(a, b);\n"
      "  input a;\n"
      "  output b;\n"
      "  assign b = a;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(design->top_modules[0]->ports.size(), 2u);
}

TEST(NonAnsiStylePortDeclarations, ExplicitPortsElaborate) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(.a(i), .b(i));\n"
      "  inout i;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NonAnsiStylePortDeclarations, BodyInoutWithNoKindIsANet) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(i);\n"
      "  inout i;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ASSERT_EQ(design->top_modules[0]->ports.size(), 1u);
  EXPECT_FALSE(design->top_modules[0]->ports[0].is_var);
}

TEST(NonAnsiStylePortDeclarations, TwoImplicitPortsSameNetElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(a, a);\n"
      "  input a;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NonAnsiStylePortDeclarations, MixedDirectionExplicitPortElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(.p({a, e}));\n"
      "  input a;\n"
      "  output e;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NonAnsiStylePortDeclarations, SignednessInheritanceElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(a, b, c, d, e, f, g, h);\n"
      "  input [7:0] a;\n"
      "  input [7:0] b;\n"
      "  input signed [7:0] c;\n"
      "  input signed [7:0] d;\n"
      "  output [7:0] e;\n"
      "  output [7:0] f;\n"
      "  output signed [7:0] g;\n"
      "  output signed [7:0] h;\n"
      "  wire signed [7:0] b;\n"
      "  wire [7:0] c;\n"
      "  logic signed [7:0] f;\n"
      "  logic [7:0] g;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NonAnsiStylePortDeclarations, DuplicateExplicitPortNameIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m(.a(x), .a(y));\n"
      "  input x, y;\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "duplicate port name '.a'", 1,
                            "23.2.2.1"));
}

TEST(NonAnsiStylePortDeclarations, PortWithoutDirectionInBodyIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m(a, b);\n"
      "  input a;\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port 'b' has no direction declaration", 1,
                            "23.2.2.1"));
}

TEST(NonAnsiStylePortDeclarations, DuplicatePortDeclarationIsError) {
  ElabFixture f;
  ElaborateSrcAllowingParseErrors(
      "module m(a);\n"
      "  input a;\n"
      "  input a;\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "duplicate port declaration for 'a'", 3,
                            "23.2.2.1"));
}

TEST(NonAnsiStylePortDeclarations, CompletePortDeclRedeclaredAsNetIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m(a);\n"
      "  input wire [7:0] a;\n"
      "  wire [7:0] a;\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "redeclaration of port 'a' that has a complete "
                            "port declaration",
                            3, "23.2.2.1"));
}

TEST(NonAnsiStylePortDeclarations, PartialPortDeclMatchingRanges) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(a);\n"
      "  input [7:0] a;\n"
      "  wire [7:0] a;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NonAnsiStylePortDeclarations, PartialPortDeclMismatchedRangesIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m(a);\n"
      "  input [7:0] a;\n"
      "  wire [3:0] a;\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "vector range of net 'a' does not match its port "
                            "declaration",
                            3, "23.2.2.1"));
}

TEST(NonAnsiStylePortDeclarations, UnsignedInterconnectPortIsAllowed) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(inout interconnect a);\n"
      "endmodule\n"
      "module top;\n"
      "  wire w;\n"
      "  child u(.a(w));\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NonAnsiStylePortDeclarations, SignedInterconnectPortIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module child(inout interconnect signed a);\n"
      "endmodule\n"
      "module top;\n"
      "  wire w;\n"
      "  child u(.a(w));\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interconnect port 'a' shall not be declared "
                            "signed",
                            1, "23.2.2.3"));
}

TEST(NonAnsiStylePortDeclarations, ImplicitPortNetSignednessFollowsPort) {
  auto unsigned_net =
      delta::MakeImplicitPortNet("a", 8, false, delta::NetType::kWire);
  EXPECT_FALSE(unsigned_net.is_signed);

  auto signed_net =
      delta::MakeImplicitPortNet("c", 8, true, delta::NetType::kWire);
  EXPECT_TRUE(signed_net.is_signed);
}

TEST(NonAnsiStylePortDeclarations, SignedPortWithoutNetDeclFollowsDeclaration) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(a, b);\n"
      "  input signed [7:0] a;\n"
      "  input [7:0] b;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* mod = design->top_modules[0];
  bool a_signed = false;
  bool b_signed = true;
  for (const auto& p : mod->ports) {
    if (p.name == "a") a_signed = p.is_signed;
    if (p.name == "b") b_signed = p.is_signed;
  }
  EXPECT_TRUE(a_signed) << "signed port with no net declaration stays signed";
  EXPECT_FALSE(b_signed) << "unsigned port with no net declaration is unsigned";
}

TEST(NonAnsiStylePortDeclarations, NetSignedMakesPortSigned) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(b);\n"
      "  input [7:0] b;\n"
      "  wire signed [7:0] b;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* mod = design->top_modules[0];
  bool port_signed = false;
  bool net_signed = false;
  for (const auto& p : mod->ports)
    if (p.name == "b") port_signed = p.is_signed;
  for (const auto& n : mod->nets)
    if (n.name == "b") net_signed = n.is_signed;
  EXPECT_TRUE(port_signed) << "port should inherit signed from its net";
  EXPECT_TRUE(net_signed);
}

TEST(NonAnsiStylePortDeclarations, PortSignedMakesNetSigned) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(c);\n"
      "  input signed [7:0] c;\n"
      "  wire [7:0] c;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* mod = design->top_modules[0];
  bool net_signed = false;
  for (const auto& n : mod->nets)
    if (n.name == "c") net_signed = n.is_signed;
  EXPECT_TRUE(net_signed) << "net should inherit signed from its port";
}

TEST(NonAnsiStylePortDeclarations, PortSignedMakesVariableSigned) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(g);\n"
      "  output signed [7:0] g;\n"
      "  logic [7:0] g;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* mod = design->top_modules[0];
  bool var_signed = false;
  for (const auto& v : mod->variables)
    if (v.name == "g") var_signed = v.is_signed;
  EXPECT_TRUE(var_signed) << "variable should inherit signed from its port";
}

TEST(NonAnsiStylePortDeclarations, PartialPortDeclAsVariableMatchingRanges) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(a);\n"
      "  input [7:0] a;\n"
      "  logic [7:0] a;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NonAnsiStylePortDeclarations,
     PartialPortDeclAsVariableMismatchedRangesIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m(a);\n"
      "  input [7:0] a;\n"
      "  logic [3:0] a;\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "vector range of variable 'a' does not match its "
                            "port declaration",
                            3, "23.2.2.1"));
}

TEST(NonAnsiStylePortDeclarations,
     CompletePortDeclRedeclaredAsVariableIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m(a);\n"
      "  input logic [7:0] a;\n"
      "  logic [7:0] a;\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "redeclaration of port 'a' that has a complete "
                            "port declaration",
                            3, "23.2.2.1"));
}

TEST(NonAnsiStylePortDeclarations, PortWithNetDeclButNoDirectionIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m(a);\n"
      "  wire a;\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port 'a' has no direction declaration", 1,
                            "23.2.2.1"));
}

TEST(NonAnsiStylePortDeclarations,
     ImplicitSimpleIdentifierPortConnectableByName) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(a);\n"
      "  input a;\n"
      "endmodule\n"
      "module top;\n"
      "  wire w;\n"
      "  child u(.a(w));\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(WarningCount(f.diag), 0u)
      << "a simple-identifier implicit port carries its name and is nameable";
}

TEST(NonAnsiStylePortDeclarations,
     ImplicitConcatenationPortNotConnectableByName) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child({a, b});\n"
      "  input a, b;\n"
      "endmodule\n"
      "module top;\n"
      "  wire x;\n"
      "  child u(.a(x));\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "port 'a' not found", 6, "23.3.2.2"));
}

TEST(NonAnsiStylePortDeclarations, ImplicitPartSelectPortNotConnectableByName) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(a[3:0]);\n"
      "  input [7:0] a;\n"
      "endmodule\n"
      "module top;\n"
      "  wire [3:0] w;\n"
      "  child u(.a(w));\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "port 'a' not found", 6, "23.3.2.2"));
}

TEST(NonAnsiStylePortDeclarations, ImplicitBitSelectPortNotConnectableByName) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(a[3]);\n"
      "  input [7:0] a;\n"
      "endmodule\n"
      "module top;\n"
      "  wire w;\n"
      "  child u(.a(w));\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "port 'a' not found", 6, "23.3.2.2"));
}

TEST(NonAnsiStylePortDeclarations, SelectPortFixKeepsSimplePortNameable) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(a);\n"
      "  input [7:0] a;\n"
      "endmodule\n"
      "module top;\n"
      "  wire [7:0] w;\n"
      "  child u(.a(w));\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(WarningCount(f.diag), 0u)
      << "a simple-identifier implicit port keeps its name after the fix";
}

TEST(NonAnsiStylePortDeclarations, PortWithoutADirectionNames23_2_2_1) {
  ElabFixture f;
  ElaborateSrc(
      "module m(a, b);\n"
      "  input a;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "has no direction declaration", 1, "23.2.2.1"));
}

TEST(NonAnsiStylePortDeclarations, ABodyDeclarationGivesAPortItsKind) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(a, b, f);\n"
      "  input a;\n"
      "  input [1:0] b; wand [1:0] b;\n"
      "  output [7:0] f; logic [7:0] f;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto& ports = design->top_modules[0]->ports;
  ASSERT_EQ(ports.size(), 3u);
  EXPECT_FALSE(ports[0].is_var);
  EXPECT_EQ(ports[0].net_type, delta::NetType::kWire);
  EXPECT_FALSE(ports[1].is_var);
  EXPECT_EQ(ports[1].net_type, delta::NetType::kWand);
  EXPECT_TRUE(ports[2].is_var);
  EXPECT_EQ(ports[2].net_type, delta::NetType::kNone);
}

TEST(NonAnsiStylePortDeclarations, AVarDeclaredPortIsACompleteVariable) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(a, b);\n"
      "  input var [1:0] a;\n"
      "  output var b;\n"
      "  wire b;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  const auto& ports = design->top_modules[0]->ports;
  ASSERT_EQ(ports.size(), 2u);
  EXPECT_TRUE(ports[0].is_var);
  EXPECT_EQ(ports[0].net_type, delta::NetType::kNone);
  EXPECT_EQ(ports[0].width, 2u);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "redeclaration of port 'b' that has a complete "
                            "port declaration",
                            4, "23.2.2.1"));
}

TEST(NonAnsiStylePortDeclarations,
     DISABLED_ANameUsedByAnImplicitAndAnExplicitPortIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m(a, .a(b));\n"
      "  input a;\n"
      "  input b;\n"
      "endmodule\n",
      f, "m");
  bool reported = false;
  for (const auto& d : f.diag.Diagnostics()) {
    reported = reported || (d.severity == delta::DiagSeverity::kError &&
                            d.loc.line == 1 && d.subclause == "23.2.2.1");
  }
  EXPECT_TRUE(reported);
}

TEST(NonAnsiStylePortDeclarations,
     DistinctImplicitAndExplicitNamesAreAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "module m(a, .c(b));\n"
      "  input a;\n"
      "  input b;\n"
      "endmodule\n",
      f, "m");
  EXPECT_FALSE(f.diag.HasErrors());
}

bool ErrorAtUnderNonAnsi(const ElabFixture& f, uint32_t line) {
  for (const auto& d : f.diag.Diagnostics()) {
    if (d.severity == delta::DiagSeverity::kError && d.loc.line == line &&
        d.subclause == "23.2.2.1") {
      return true;
    }
  }
  return false;
}

TEST(NonAnsiBodyPortTypes, DISABLED_AnInoutVariableBodyPortIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m(a);\n"
      "  inout var logic a;\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ErrorAtUnderNonAnsi(f, 2));
}

TEST(NonAnsiBodyPortTypes, AnInoutNetBodyPortWithADataTypeIsAccepted) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(a);\n"
      "  inout wire logic [2:0] a;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  ASSERT_EQ(design->top_modules[0]->ports.size(), 1u);
  EXPECT_EQ(design->top_modules[0]->ports[0].width, 3u);
}

TEST(NonAnsiBodyPortTypes, DISABLED_BodyInterconnectPortsTakeTheirStatedWidth) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(a, b);\n"
      "  inout interconnect a;\n"
      "  input interconnect [3:0] b;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  ASSERT_EQ(design->top_modules[0]->ports.size(), 2u);
  EXPECT_EQ(design->top_modules[0]->ports[0].width, 1u);
  EXPECT_EQ(design->top_modules[0]->ports[1].width, 4u);
}

TEST(NonAnsiBodyPortTypes,
     DISABLED_ABodyInterconnectPortWithADataTypeIsReportedAtTheType) {
  ElabFixture f;
  ElaborateSrcAllowingParseErrors(
      "module m(a);\n"
      "  input interconnect logic a;\n"
      "endmodule\n",
      f, "m");
  bool at_type = false;
  bool at_keyword = false;
  for (const auto& d : f.diag.Diagnostics()) {
    if (d.severity != delta::DiagSeverity::kError || d.loc.line != 2) continue;
    at_type = at_type || (d.loc.column == 22 && d.subclause == "23.2.2.1");
    at_keyword = at_keyword || d.loc.column == 9;
  }
  EXPECT_TRUE(at_type);
  EXPECT_FALSE(at_keyword);
}

TEST(NonAnsiPortExpressionNames,
     DISABLED_AnUndeclaredConcatenationElementIsReported) {
  for (const char* src : {"module m({a, b});\n  input a;\nendmodule\n",
                          "module m({a, b[1:0]});\n  input a;\nendmodule\n"}) {
    ElabFixture f;
    ElaborateSrc(src, f, "m");
    EXPECT_TRUE(ErrorAtUnderNonAnsi(f, 1)) << src;
  }
}

TEST(NonAnsiPortExpressionNames,
     DISABLED_AnUndeclaredNameInAnExplicitPortIsReported) {
  for (const char* src : {"module m(.p(x));\nendmodule\n",
                          "module m(.p({x, y}));\n  input x;\nendmodule\n"}) {
    ElabFixture f;
    ElaborateSrc(src, f, "m");
    EXPECT_TRUE(ErrorAtUnderNonAnsi(f, 1)) << src;
  }
}

TEST(NonAnsiPortExpressionNames,
     PortExpressionsWhoseNamesAreAllDeclaredAreAccepted) {
  for (const char* src :
       {"module m({a, b});\n  input a;\n  input b;\nendmodule\n",
        "module m({a, b[1:0]});\n  input a;\n  input [1:0] b;\nendmodule\n",
        "module m(.p(x));\n  input x;\nendmodule\n",
        "module m(.p({x, y}));\n  input x, y;\nendmodule\n"}) {
    ElabFixture f;
    ElaborateSrc(src, f, "m");
    EXPECT_FALSE(f.diag.HasErrors()) << src;
  }
}

struct RedeclaredPort {
  const char* direction;
  const char* object;
};

constexpr RedeclaredPort kRedeclaredPorts[] = {{"output", "reg"},
                                               {"output", "logic"},
                                               {"input", "wire"},
                                               {"inout", "tri"}};

std::string RedeclaredPortDesign(const RedeclaredPort& each, const char* head,
                                 const char* range, const char* instance) {
  return "parameter U = 4;\nmodule d" + std::string(head) + "  " +
         each.direction + " [N-1:0] p;\n  " + each.object + " " + range +
         " p;\nendmodule\nmodule t;\n  " + instance + "\nendmodule\n";
}

TEST(RedeclaredPortRange, TheSameRangeOfAParameterMatches) {
  for (const RedeclaredPort& each : kRedeclaredPorts) {
    for (const char* head :
         {"(p);\n  parameter N = 4;\n", " #(parameter N = 4) (p);\n",
          "(p);\n  localparam N = U;\n"}) {
      const std::string kSrc =
          RedeclaredPortDesign(each, head, "[N-1:0]", "d u();");
      SCOPED_TRACE(kSrc);
      ElabFixture f;
      ElaborateSrc(kSrc, f, "t");
      EXPECT_FALSE(f.diag.HasErrors());
    }
    for (const char* instance : {"d #(8) u();", "d u(); defparam u.N = 8;"}) {
      const std::string kSrc = RedeclaredPortDesign(
          each, "(p);\n  parameter N = 4;\n", "[N-1:0]", instance);
      SCOPED_TRACE(kSrc);
      ElabFixture f;
      ElaborateSrc(kSrc, f, "t");
      EXPECT_FALSE(f.diag.HasErrors());
    }
  }
}

TEST(RedeclaredPortRange, ARangeThatDiffersOnceTheParameterIsKnownIsReported) {
  for (const RedeclaredPort& each : kRedeclaredPorts) {
    const std::string kSrc = RedeclaredPortDesign(
        each, "(p);\n  parameter N = 4;\n", "[N:0]", "d u();");
    SCOPED_TRACE(kSrc);
    ElabFixture f;
    ElaborateSrc(kSrc, f, "t");
    const bool kNet =
        std::string(each.object) == "wire" || std::string(each.object) == "tri";
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              std::string("vector range of ") +
                                  (kNet ? "net" : "variable") +
                                  " 'p' does not match its port declaration",
                              5, "23.2.2.1"));
  }
}

struct HeaderPort {
  std::string_view header;
  std::string_view body;
  uint32_t width;
};

constexpr std::string_view kVariableOfWords = "output logic [3:0][4:0] r;";
constexpr std::string_view kNetOfWords = "input [3:0][4:0] r;";
constexpr std::string_view kTwoVectors =
    "output logic [3:0] b; output logic [2:0] c;";

constexpr HeaderPort kHeaderPorts[] = {
    {"r[0]", kVariableOfWords, 5},    {".P(r[0])", kVariableOfWords, 5},
    {"r[1:0]", kVariableOfWords, 10}, {".P(r[1:0])", kVariableOfWords, 10},
    {"r[0]", kNetOfWords, 5},         {".P(r[0])", kNetOfWords, 5},
    {"r[1:0]", kNetOfWords, 10},      {".P(r[1:0])", kNetOfWords, 10},
    {"{b, c}", kTwoVectors, 7},       {".P({b, c})", kTwoVectors, 7},
};

TEST(NonAnsiPortExpressionType, APortHasTheWidthOfItsExpression) {
  for (const HeaderPort& each : kHeaderPorts) {
    const std::string kSrc = "module m(" + std::string(each.header) + ");\n  " +
                             std::string(each.body) + "\nendmodule\n";
    SCOPED_TRACE(kSrc);
    ElabFixture f;
    auto* design = ElaborateSrc(kSrc, f, "m");
    ASSERT_NE(design, nullptr);
    EXPECT_FALSE(f.has_errors);
    const auto& ports = design->top_modules[0]->ports;
    ASSERT_FALSE(ports.empty());
    EXPECT_EQ(ports[0].width, each.width);
  }
}

TEST(NonAnsiPortExpressionType, ANetMadeSignedByItsPortMakesTheExpressionSo) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(c, .P(c));\n"
      "  input signed [7:0] c;\n"
      "  wire [7:0] c;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto& ports = design->top_modules[0]->ports;
  ASSERT_EQ(ports.size(), 2u);
  EXPECT_EQ(ports[1].name, "P");
  EXPECT_EQ(ports[1].width, 8u);
  EXPECT_TRUE(ports[1].is_signed);
}

TEST(NonAnsiStylePortDeclarations, TheEmptyEscapedNameNamesOneExplicitPort) {
  ElabFixture f;
  ElaborateSrc(
      "module m(.\\ (x), .\\ (y));\n"
      "  input x, y;\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "duplicate port name '.'", 1,
                            "23.2.2.1"));
  EXPECT_TRUE(
      ElabOk("module m(.\\ (x), .p(y));\n"
             "  input x, y;\n"
             "endmodule\n"));
}

TEST(NonAnsiStylePortDeclarations, TwoEmptyPositionsShareNoName) {
  EXPECT_TRUE(
      ElabOk("module m(a, , , b);\n"
             "  input a, b;\n"
             "endmodule\n"));
}

TEST(RedeclaredPortRange, AnotherRangeOfTheSameSizeIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module c(a, b, d, e, f);
  input [7:0] a, b, e;
  input d, f;
  wire [0:7] a;
  logic [8:1] b;
  logic [0:0] d;
  logic [7:0] e;
  wire f;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "vector range of net 'a' does not match its port declaration", 4,
      "23.2.2.1"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "vector range of variable 'b' does not match its port declaration", 5,
      "23.2.2.1"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "vector range of variable 'd' does not match its port declaration", 6,
      "23.2.2.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(RedeclaredPortRange, OtherPackedDimensionsOfTheSameSizeAreReported) {
  ElabFixture f;
  ElaborateSrc(R"(module c(a, b, d);
  parameter N = 4;
  output [3:0][1:0] a, b;
  output [N-1:0][1:0] d;
  logic [1:0][3:0] a;
  logic [7:0] b;
  logic [3:0][2-1:0] d;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "vector range of variable 'a' does not match its port declaration", 5,
      "23.2.2.1"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "vector range of variable 'b' does not match its port declaration", 6,
      "23.2.2.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

struct RedeclaredByTypedef {
  const char* design;
  const char* kind;
  uint32_t line;
};

TEST(RedeclaredPortRange, ATypedefOfAVectorWithOtherBoundsIsReported) {
  const RedeclaredByTypedef kDesigns[] = {
      {R"(module c(a);
  typedef logic [0:7] turned;
  input [7:0] a;
  turned a;
endmodule
)",
       "variable", 4},
      {R"(module c(a);
  typedef logic [0:7] turned;
  typedef turned again;
  input [7:0] a;
  again a;
endmodule
)",
       "variable", 5},
      {R"(module c #(type T = logic [8:1]) (a);
  input [7:0] a;
  T a;
endmodule
)",
       "variable", 3},
      {R"(module c(a);
  typedef logic [0:7] turned;
  input [7:0] a;
  wire turned a;
endmodule
)",
       "net", 4},
      {R"(module c(a);
  typedef logic [3:0] nibble;
  input [7:0] a;
  nibble a;
endmodule
)",
       "variable", 4},
      {R"(module c(a);
  typedef logic [7:0] octet;
  input a;
  octet a;
endmodule
)",
       "variable", 4},
  };
  for (const RedeclaredByTypedef& each : kDesigns) {
    SCOPED_TRACE(each.design);
    ElabFixture f;
    ElaborateSrc(each.design, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              std::string("vector range of ") + each.kind +
                                  " 'a' does not match its port declaration",
                              each.line, "23.2.2.1"));
    EXPECT_EQ(f.diag.ErrorCount(), 1u);
  }
}

TEST(RedeclaredPortRange, APackedStructureOfThePortsSizeIsAccepted) {
  ElabFixture f;
  ElaborateSrc(R"(module c(a);
  typedef struct packed {logic [3:0] hi, lo;} pair;
  input [7:0] a;
  pair a;
endmodule
)",
               f);
  EXPECT_FALSE(f.diag.HasErrors());
}

struct OutsideNameUsed {
  const char* design;
  const char* report;
  std::vector<uint32_t> lines;
};

TEST(ExplicitPortName, AUseOfTheOutsideNameInsideIsReported) {
  const std::string kUnresolved = "reference to unresolved identifier 'w'";
  const OutsideNameUsed kDesigns[] = {
      {R"(module mid(.w(x), .v(y));
  input x;
  output y;
  assign y = w;
endmodule
)",
       kUnresolved.c_str(),
       {4}},
      {R"(module mid(.w(x));
  input x;
  initial #1 $display("%b", w);
endmodule
)",
       kUnresolved.c_str(),
       {3}},
      {R"(module mid(input .w(x), output .v(y));
  wire x, y;
  assign y = w;
  initial #1 $display("%b", w);
endmodule
)",
       kUnresolved.c_str(),
       {3, 4}},
      {R"(module mid(.w(x));
  output x;
  logic x;
  initial w = 1;
endmodule
)",
       "undeclared identifier 'w'",
       {4}},
  };
  for (const OutsideNameUsed& each : kDesigns) {
    SCOPED_TRACE(each.design);
    ElabFixture f;
    ElaborateSrc(each.design, f);
    for (uint32_t line : each.lines)
      EXPECT_TRUE(
          ReportedError(f.diag.Diagnostics(), each.report, line, "23.9"));
    EXPECT_EQ(f.diag.ErrorCount(), each.lines.size());
  }
}

TEST(DeclaredAgainBehindAnExplicitPort, IsHeldToItsPortDeclaration) {
  ExpectEachReported(
      "23.2.2.1",
      {
          {R"(module mid(.w(x));
  inout [3:0] x;
  wire [7:0] x;
endmodule
)",
           "vector range of net 'x' does not match its port declaration", 3},
          {R"(module mid(.w({x, y}));
  inout wire x;
  wire x;
  inout y;
  wire y;
endmodule
)",
           "redeclaration of port 'x' that has a complete port declaration", 3},
      });
}

TEST(PortExpressionOfAVariableSelect, ItAloneIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module mid(.w(x[i]));
  output [1:0] x;
  int i;
endmodule
module t;
  uwire p;
  mid m(.w(p));
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "a port expression selects with an expression that is not constant", 1,
      "A.1.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
