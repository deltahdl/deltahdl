#include <gtest/gtest.h>

#include <string>

#include "fixture_parser.h"
#include "helpers_reported_error.h"
#include "simulator/udp_eval.h"

using namespace delta;

namespace {

TEST(UdpDeclGrammar, PrimitiveKeywordIntroducesUdp) {
  auto r = Parse(
      "primitive udp_buf (output out, input in);\n"
      "  table 0 : 0; 1 : 1; endtable\n"
      "endprimitive\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->udps.size(), 1u);
  EXPECT_EQ(r.cu->udps[0]->name, "udp_buf");
}

TEST(UdpDeclGrammar, AnsiCombinational) {
  auto r = Parse(
      "primitive and_gate(output out, input a, input b);\n"
      "  table\n"
      "    0 0 : 0;\n"
      "    0 1 : 0;\n"
      "    1 0 : 0;\n"
      "    1 1 : 1;\n"
      "  endtable\n"
      "endprimitive\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->udps.size(), 1u);
  auto* udp = r.cu->udps[0];
  EXPECT_EQ(udp->name, "and_gate");
  EXPECT_EQ(udp->output_name, "out");
  EXPECT_FALSE(udp->is_sequential);
  ASSERT_EQ(udp->input_names.size(), 2u);
  EXPECT_EQ(udp->input_names[0], "a");
  EXPECT_EQ(udp->input_names[1], "b");
  ASSERT_EQ(udp->table.size(), 4u);
}

TEST(UdpDeclGrammar, NonAnsiWithPortDecls) {
  auto r = Parse(
      "primitive inv(out, in);\n"
      "  output out;\n"
      "  input in;\n"
      "  table\n"
      "    0 : 1;\n"
      "    1 : 0;\n"
      "  endtable\n"
      "endprimitive\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->udps.size(), 1u);
  auto* udp = r.cu->udps[0];
  EXPECT_EQ(udp->name, "inv");
  EXPECT_EQ(udp->output_name, "out");
  ASSERT_EQ(udp->input_names.size(), 1u);
  EXPECT_EQ(udp->input_names[0], "in");
}

TEST(UdpDeclGrammar, UdpDefinitionWithoutEndprimitiveIsError) {
  auto r = Parse(
      "primitive inv(output y, input a);\n"
      "  table\n"
      "    0 : 1;\n"
      "    1 : 0;\n"
      "  endtable\n");
  EXPECT_TRUE(
      ReportedError(r.diags, "expected 'endprimitive', got EOF", 6, "29.3"));
}

TEST(UdpDeclGrammar, UdpWithNoOutputPortRejected) {
  auto r = Parse(
      "primitive p(a, b);\n"
      "  input a;\n"
      "  input b;\n"
      "  table 0 0 : 0; 1 1 : 1; endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(r.diags, "UDP shall have exactly one output port",
                            1, "29.3.1"));
}

TEST(UdpDeclGrammar, UdpWithNoInputPortsRejected) {
  auto r = Parse(
      "primitive p(q);\n"
      "  output q;\n"
      "  table : 0; endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(r.diags, "UDP shall have at least one input port",
                            1, "29.3.1"));
}

TEST(UdpDeclGrammar, UdpAnsiHeaderWithNoInputPortRejected) {
  auto r = Parse(
      "primitive p(output q);\n"
      "  table : 0; endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(r.diags, "UDP shall have at least one input port",
                            1, "29.3.1"));
}

TEST(UdpDeclGrammar, UdpWithDuplicateOutputsRejected) {
  auto r = Parse(
      "primitive p(a, b, c);\n"
      "  output a;\n"
      "  output b;\n"
      "  input c;\n"
      "  table 0 : 0; endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(r.diags, "UDP shall have exactly one output port",
                            3, "29.3.1"));
}

TEST(UdpDeclGrammar, UdpDuplicateOutputInAnsiHeaderRejected) {
  auto r = Parse(
      "primitive p(output a,\n"
      "            output b,\n"
      "            input c);\n"
      "  table 0 0 : 0; endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(r.diags, "UDP shall have exactly one output port",
                            2, "29.3.1"));
}

TEST(UdpDeclGrammar, UdpInoutPortInAnsiHeaderRejected) {
  auto r = Parse(
      "primitive p(output o, inout io);\n"
      "  table 0 : 0; endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "UDP ports shall be input or output; inout not permitted", 1,
      "29.3.1"));
}

TEST(UdpDeclGrammar, UdpInoutPortInNonAnsiDeclRejected) {
  auto r = Parse(
      "primitive p(o, io);\n"
      "  output o;\n"
      "  inout io;\n"
      "  table 0 : 0; endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "UDP ports shall be input or output; inout not permitted", 3,
      "29.3.1"));
}

TEST(UdpDeclGrammar, UdpInoutAsLeadingPortRejected) {
  auto r = Parse(
      "primitive p(inout io, output o, input a);\n"
      "  table 0 : 0; endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "UDP ports shall be input or output; inout not permitted", 1,
      "29.3.1"));
}

TEST(UdpDeclGrammar, UdpVectorOutputInAnsiHeaderRejected) {
  auto r = Parse(
      "primitive p(output [3:0] q, input a);\n"
      "  table 0 : 0; endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(
      r.diags,
      "a UDP port carries a single bit, so it cannot take a vector range", 1,
      "29.3.1"));
}

TEST(UdpDeclGrammar, UdpVectorInputInAnsiHeaderRejected) {
  auto r = Parse(
      "primitive p(output q, input [3:0] a);\n"
      "  table 0 : 0; endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(
      r.diags,
      "a UDP port carries a single bit, so it cannot take a vector range", 1,
      "29.3.1"));
}

TEST(UdpDeclGrammar, UdpVectorOutputInNonAnsiDeclRejected) {
  auto r = Parse(
      "primitive p(q, a);\n"
      "  output [3:0] q;\n"
      "  input a;\n"
      "  table 0 : 0; endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(
      r.diags,
      "a UDP port carries a single bit, so it cannot take a vector range", 2,
      "29.3.1"));
}

TEST(UdpDeclGrammar, UdpVectorInputInNonAnsiDeclRejected) {
  auto r = Parse(
      "primitive p(o, a);\n"
      "  output o;\n"
      "  input [3:0] a;\n"
      "  table 0 : 0; endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(
      r.diags,
      "a UDP port carries a single bit, so it cannot take a vector range", 3,
      "29.3.1"));
}

TEST(UdpDeclGrammar, UdpOutputNotFirstInNonAnsiPortListRejected) {
  auto r = Parse(
      "primitive p(a, q);\n"
      "  input a;\n"
      "  output q;\n"
      "  table 0 : 0; endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "a UDP's output has to lead its port list, ahead of every input",
      1, "29.3.1"));
}

TEST(UdpDeclGrammar, UdpOutputNotFirstInAnsiHeaderRejected) {
  auto r = Parse(
      "primitive p(input a,\n"
      "            output o);\n"
      "  table 0 : 0; endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "a UDP's output has to lead its port list, ahead of every input",
      1, "29.3.1"));
}

TEST(UdpDeclGrammar,
     UdpAnsiHeaderWithOutputSecondStillReadsItsPortsAsDeclarations) {
  auto r = Parse(
      "primitive p(input a,\n"
      "            output o);\n"
      "  table 0 : 0; endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "a UDP's output has to lead its port list, ahead of every input",
      1, "29.3.1"));
  ASSERT_NE(r.cu, nullptr);
  ASSERT_EQ(r.cu->udps.size(), 1u);
  auto* udp = r.cu->udps[0];
  EXPECT_EQ(udp->output_name, "o");
  ASSERT_EQ(udp->input_names.size(), 1u);
  EXPECT_EQ(udp->input_names[0], "a");
}

TEST(UdpDeclGrammar, ExternUdpDuplicateOutputRejected) {
  auto r = Parse(
      "extern primitive p(output a,\n"
      "                   output b);\n");
  EXPECT_TRUE(ReportedError(r.diags, "UDP shall have exactly one output port",
                            2, "29.3.1"));
}

TEST(UdpDeclGrammar, ExternUdpOutputNotFirstRejected) {
  auto r = Parse(
      "extern primitive p(input a,\n"
      "                   output o);\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "a UDP's output has to lead its port list, ahead of every input",
      1, "29.3.1"));
}

TEST(UdpDeclGrammar, UdpHeaderWithoutStateTableRejected) {
  auto r = Parse(
      "primitive p(output o, input a);\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(r.diags, "expected 'table', got 'endprimitive'", 2,
                            "29.3.4"));
}

TEST(UdpDeclGrammar, AnsiFirstInputWithoutTheInputKeywordRejected) {
  auto r = Parse(
      "primitive p1(output q, a);\n"
      "  table\n"
      "    0 : 1;\n"
      "    1 : 0;\n"
      "  endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "the first input of a UDP's port list is declared with 'input'",
      1, "29.3"));
}

TEST(UdpDeclGrammar, AnsiInputListContinuesWithoutTheKeyword) {
  auto r = Parse(
      "primitive p2(output q, input a, b);\n"
      "  table\n"
      "    0 0 : 1;\n"
      "    1 ? : 0;\n"
      "    ? 1 : 0;\n"
      "  endtable\n"
      "endprimitive\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->udps[0]->input_names.size(), 2u);
  EXPECT_EQ(r.cu->udps[0]->input_names[1], "b");
}

constexpr const char* kVectorPortMessage =
    "a UDP port carries a single bit, so it cannot take a vector range";
constexpr const char* kInoutPortMessage =
    "UDP ports shall be input or output; inout not permitted";

TEST(UdpDeclGrammar, UdpInoutPortInExternPrototypeRejected) {
  auto r = Parse("extern primitive p(output o, inout io);\n");
  EXPECT_TRUE(ReportedError(r.diags, kInoutPortMessage, 1, "29.3.1"));
}

TEST(UdpDeclGrammar, UdpInoutPortInWildcardHeaderDeclRejected) {
  auto r = Parse(
      "primitive p(.*);\n"
      "  output o;\n"
      "  inout io;\n"
      "  table 0 : 0; endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(r.diags, kInoutPortMessage, 3, "29.3.1"));
}

TEST(UdpDeclGrammar, UdpVectorRegOutputInAnsiHeaderRejected) {
  auto r = Parse(
      "primitive p(output reg [1:0] q, input c);\n"
      "  table r : ? : 1; endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(r.diags, kVectorPortMessage, 1, "29.3.1"));
}

TEST(UdpDeclGrammar, DISABLED_UdpVectorRegDeclInNonAnsiBodyRejected) {
  auto r = Parse(
      "primitive p(q, c);\n"
      "  output q; reg [1:0] q;\n"
      "  input c;\n"
      "  table r : ? : 1; endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(r.diags, kVectorPortMessage, 2, "29.3.1"));
}

TEST(UdpDeclGrammar, UdpVectorOutputInExternPrototypeRejected) {
  auto r = Parse("extern primitive p(output [1:0] q, input a);\n");
  EXPECT_TRUE(ReportedError(r.diags, kVectorPortMessage, 1, "29.3.1"));
}

TEST(UdpDeclGrammar, UdpVectorInputInExternPrototypeRejected) {
  auto r = Parse("extern primitive p(output q, input [1:0] a);\n");
  EXPECT_TRUE(ReportedError(r.diags, kVectorPortMessage, 1, "29.3.1"));
}

TEST(UdpDeclGrammar, UdpVectorInputInWildcardHeaderDeclRejected) {
  auto r = Parse(
      "primitive p(.*);\n"
      "  output q;\n"
      "  input [1:0] a;\n"
      "  table 0 : 0; endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(r.diags, kVectorPortMessage, 3, "29.3.1"));
}

TEST(UdpDeclGrammar, UdpVectorOutputInWildcardHeaderDeclRejected) {
  auto r = Parse(
      "primitive p(.*);\n"
      "  output [1:0] q;\n"
      "  input a;\n"
      "  table 0 : 0; endtable\n"
      "endprimitive\n");
  EXPECT_TRUE(ReportedError(r.diags, kVectorPortMessage, 2, "29.3.1"));
}

TEST(UdpDeclGrammar, UdpScalarPortsInWildcardHeaderDeclAccepted) {
  auto r = Parse(
      "primitive p(.*);\n"
      "  output q;\n"
      "  input a;\n"
      "  table 0 : 0; endtable\n"
      "endprimitive\n");
  EXPECT_FALSE(r.has_errors);
}

TEST(UdpDeclGrammar, APortCutOffInItsRangeIsReported) {
  auto r = Parse("primitive p(output [7");
  EXPECT_TRUE(ReportedError(
      r.diags,
      "a UDP port carries a single bit, so it cannot take a vector range", 1,
      "29.3.1"));
  EXPECT_TRUE(
      ReportedError(r.diags, "expected identifier, got EOF", 1, "29.3.1"));
}

TEST(UdpDeclGrammar, AnInoutDeclarationCutOffByTheEndIsReported) {
  auto r = Parse(
      "primitive p(y, a);\n"
      "  output y;\n"
      "  inout a");
  EXPECT_TRUE(ReportedError(
      r.diags, "UDP ports shall be input or output; inout not permitted", 3,
      "29.3.1"));
  EXPECT_TRUE(ReportedError(r.diags, "expected 'table', got EOF", 3, "29.3.4"));
}

TEST(UdpDeclGrammar, AnInputNamedByTheEmptyEscapedIdentifierCannotLead) {
  const std::string kBody =
      "  output q;\n"
      "  input \\ ;\n"
      "  table\n"
      "    0 : 0;\n"
      "    1 : 1;\n"
      "  endtable\n"
      "endprimitive\n";
  EXPECT_TRUE(ReportedError(
      Parse("primitive p(\\ , q);\n" + kBody).diags,
      "a UDP's output has to lead its port list, ahead of every input", 1,
      "29.3.1"));
  EXPECT_TRUE(ParseOk("primitive p(q, \\ );\n" + kBody));
}

}  // namespace
