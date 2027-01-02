#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "common/diagnostic.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(SpecifyTerminalElaboration, TerminalBitSelectElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input [7:0] a, output [7:0] b);\n"
      "  specify\n"
      "    (a[3] => b[0]) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(SpecifyTerminalElaboration, TerminalPartSelectElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input [7:0] a, output [7:0] b);\n"
      "  specify\n"
      "    (a[7:0] => b[7:0]) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(SpecifyTerminalElaboration, TerminalIndexedPartSelectElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input [7:0] a, output [7:0] b);\n"
      "  specify\n"
      "    (a[0+:4] => b[7-:4]) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(SpecifyTerminalElaboration, InoutPortAcceptedAsInputIdentifier) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(inout wire io, output o);\n"
      "  specify\n"
      "    (io => o) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(SpecifyTerminalElaboration, InoutPortAcceptedAsOutputIdentifier) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input i, inout wire io);\n"
      "  specify\n"
      "    (i => io) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(SpecifyTerminalElaboration, OutputPortRejectedAsInputIdentifier) {
  ElabFixture f;
  ElaborateSrc(
      "module m(output o);\n"
      "  specify\n"
      "    (o => o) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "module path source 'o' must be connected to an input or inout port", 3,
      "30.4.1"));
}

TEST(SpecifyTerminalElaboration, InputPortRejectedAsOutputIdentifier) {
  ElabFixture f;
  ElaborateSrc(
      "module m(input i);\n"
      "  specify\n"
      "    (i => i) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "module path destination 'i' must be connected to an "
                    "output or inout port",
                    3, "30.4.1"));
}

TEST(SpecifyTerminalElaboration, RefPortRejectedAsInputIdentifier) {
  ElabFixture f;
  ElaborateSrc(
      "module m(ref logic v, output o);\n"
      "  specify\n"
      "    (v => o) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "ref port 'v' cannot be used as a terminal in a specify block", 3,
      "25.6"));
}

TEST(SpecifyTerminalElaboration, RefPortRejectedAsOutputIdentifier) {
  ElabFixture f;
  ElaborateSrc(
      "module m(input i, ref logic v);\n"
      "  specify\n"
      "    (i => v) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "ref port 'v' cannot be used as a terminal in a specify block", 3,
      "25.6"));
}

TEST(SpecifyTerminalElaboration, PlainInputAndOutputPortsAcceptedAsTerminals) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input i, output o);\n"
      "  specify\n"
      "    (i => o) = 5;\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(SpecifyTerminalElaboration, InterfacePortFormElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "interface Bus;\n"
      "  wire a, x;\n"
      "endinterface\n"
      "module m(Bus bus);\n"
      "  specify\n"
      "    (bus.a => bus.x) = 5;\n"
      "  endspecify\n"
      "endmodule\n"
      "module top;\n"
      "  Bus b();\n"
      "  m u(b);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

std::string PathIn(const std::string& head, const std::string& path) {
  return head +
         "\n"
         "  specify\n"
         "    " +
         path +
         "\n"
         "  endspecify\n"
         "endmodule\n";
}

bool ElaboratesClean(const std::string& src) {
  ElabFixture f;
  ElaborateSrc(src, f);
  return !f.has_errors;
}

bool AnErrorStandsOnLine(const std::string& src, uint32_t line) {
  ElabFixture f;
  ElaborateSrc(src, f);
  for (const auto& d : f.diag.Diagnostics()) {
    if (d.severity == DiagSeverity::kError && d.loc.line == line) return true;
  }
  return false;
}

void ExpectPathReported(const std::string& src, const std::string& message) {
  ElabFixture f;
  ElaborateSrc(src, f);
  uint32_t line = LineHolding(src, "    ");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message, line, "30.4.1"))
      << src;
}

TEST(SpecifyTerminalElaboration, AnOutputPortIsNoSourceOfAnEdgeSensitivePath) {
  const std::string kHead = "module m(input i, clk, output o, o2);";
  ExpectPathReported(PathIn(kHead, "(posedge o2 => (o : i)) = 1;"),
                     "module path source 'o2' must be connected to an input "
                     "or inout port");
  EXPECT_TRUE(ElaboratesClean(PathIn(kHead, "(posedge clk => (o : i)) = 1;")));
}

TEST(SpecifyTerminalElaboration, AnUnconnectedNetIsNoSourceOfAConditionalPath) {
  const std::string kHead = "module m(input c, i, output y); wire x;";
  for (const char* path : {"if (c) (x => y) = 1;", "ifnone (x => y) = 1;"}) {
    ExpectPathReported(
        PathIn(kHead, path),
        "module path source 'x' is not connected to an input or inout port");
  }
  EXPECT_TRUE(ElaboratesClean(PathIn(kHead, "if (c) (i => y) = 1;")));
  EXPECT_TRUE(ElaboratesClean(PathIn(kHead, "ifnone (i => y) = 1;")));
}

TEST(SpecifyTerminalElaboration, ABitSelectOfAnOutputPortIsNoSource) {
  const std::string kHead = "module m(input [1:0] i, output [1:0] o, p);";
  ExpectPathReported(
      PathIn(kHead, "(o[0] => p[0]) = 1;"),
      "module path source 'o' must be connected to an input or inout port");
  EXPECT_TRUE(ElaboratesClean(PathIn(kHead, "(i[0] => p[0]) = 1;")));
}

TEST(SpecifyTerminalElaboration,
     AnInputPortIsNoDestinationOfAnEdgeSensitiveOrConditionalPath) {
  const std::string kHead = "module m(input en, clk, d, i2, output o);";
  for (const char* path :
       {"(posedge clk => (i2 +: d)) = 5;", "if (en) (d => i2) = 5;"}) {
    ExpectPathReported(PathIn(kHead, path),
                       "module path destination 'i2' must be connected to an "
                       "output or inout port");
  }
  EXPECT_TRUE(ElaboratesClean(PathIn(kHead, "(posedge clk => (o +: d)) = 5;")));
  EXPECT_TRUE(ElaboratesClean(PathIn(kHead, "if (en) (d => o) = 5;")));
}

TEST(SpecifyTerminalElaboration,
     ALocalVariableIsNoDestinationButAnOutputRegIs) {
  const std::string kHead = "module m(input a, output reg r); logic v;";
  ExpectPathReported(PathIn(kHead, "(a => v) = 5;"),
                     "module path destination 'v' is not connected to an "
                     "output or inout port");
  EXPECT_TRUE(ElaboratesClean(PathIn(kHead, "(a => r) = 5;")));
}

void ExpectNoInterfaceSignal(const std::string& src,
                             const std::string& terminal) {
  ElabFixture f;
  ElaborateSrc(src, f);
  uint32_t line = LineHolding(src, "    ");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      terminal + " is not a signal of an interface port of the module", line,
      "25.6"))
      << src;
}

TEST(SpecifyTerminalElaboration, ASourceDeclaredNowhereIsRejected) {
  const std::string kHead = "module m(input i, output b);";
  ExpectPathReported(
      PathIn(kHead, "(nosuch => b) = 5;"),
      "module path source 'nosuch' is not connected to an input or inout port");
  ExpectNoInterfaceSignal(PathIn(kHead, "(bus.a => b) = 5;"),
                          "module path source 'bus.a'");
  EXPECT_TRUE(ElaboratesClean(PathIn(kHead, "(i => b) = 5;")));
}

const char* const kBus =
    "interface Bus;\n"
    "  logic a, b;\n"
    "endinterface\n";

TEST(SpecifyTerminalElaboration, ADestinationThatIsNoOutputIsRejected) {
  const std::string kHead = "module m(input i, output o);";
  ExpectPathReported(PathIn(kHead, "(i => nosuch) = 5;"),
                     "module path destination 'nosuch' is not connected to an "
                     "output or inout port");
  ExpectNoInterfaceSignal(PathIn(kHead, "(i => bus.x) = 5;"),
                          "module path destination 'bus.x'");
  ExpectNoInterfaceSignal(
      kBus + PathIn("module m(input i, Bus p);", "(i => p.zz) = 5;"),
      "module path destination 'p.zz'");
  ExpectNoInterfaceSignal(
      kBus + PathIn(kHead + " Bus bi();", "(i => bi.b) = 5;"),
      "module path destination 'bi.b'");
  EXPECT_TRUE(
      ElaboratesClean("interface Bus;\n"
                      "  wire a, b;\n"
                      "endinterface\n"
                      "module m(input i, Bus p);\n"
                      "  specify\n"
                      "    (i => p.b) = 5;\n"
                      "  endspecify\n"
                      "endmodule\n"
                      "module top;\n"
                      "  Bus b();\n"
                      "  wire i;\n"
                      "  m u(i, b);\n"
                      "endmodule\n"));
}

TEST(SpecifyTerminalElaboration, AMemberOfAStructurePortIsNoTerminal) {
  const std::string kPair =
      "typedef struct packed { logic a, b; } pair;\n"
      "module m(input pair s, output o);";
  ExpectNoInterfaceSignal(PathIn(kPair, "(s.a => o) = 5;"),
                          "module path source 's.a'");
  EXPECT_TRUE(ElaboratesClean(PathIn(kPair, "(s *> o) = 5;")));
}

const char* const kEveryKindOfMember =
    "interface Sub(input x);\n"
    "endinterface\n"
    "interface Bus(e, {c, d});\n"
    "  input e, c;\n"
    "  output d;\n"
    "  wire w;\n"
    "  logic v;\n"
    "  assign n = v;\n"
    "  Sub s(j);\n"
    "  function void t();\n"
    "  endfunction\n"
    "  modport mp(input v, import t);\n"
    "endinterface\n";

TEST(SpecifyTerminalElaboration, EachNetAndPortOfAnInterfaceIsOne) {
  const std::string kHead =
      std::string(kEveryKindOfMember) + "module m(Bus p, output o);";
  EXPECT_TRUE(
      ElaboratesClean("interface Sub(input x);\n"
                      "endinterface\n"
                      "interface Bus(e, {c, d}, f);\n"
                      "  input e, c, d;\n"
                      "  output f;\n"
                      "  wire w;\n"
                      "  logic v;\n"
                      "  assign n = v;\n"
                      "  Sub s(j);\n"
                      "endinterface\n"
                      "module m(Bus p, output o);\n"
                      "  specify\n"
                      "    (p.e => o) = 5;\n"
                      "    (p.c => o) = 5;\n"
                      "    (p.d => o) = 5;\n"
                      "    (p.f => o) = 5;\n"
                      "    (p.w => o) = 5;\n"
                      "    (p.n => o) = 5;\n"
                      "    (p.j => o) = 5;\n"
                      "  endspecify\n"
                      "endmodule\n"
                      "module top;\n"
                      "  Bus b();\n"
                      "  wire o;\n"
                      "  m u(b, o);\n"
                      "endmodule\n"));
  for (const char* name : {"t", "s", "zz"}) {
    const std::string kTerminal = "p." + std::string(name);
    ExpectNoInterfaceSignal(PathIn(kHead, "(" + kTerminal + " => o) = 5;"),
                            "module path source '" + kTerminal + "'");
  }
}

TEST(SpecifyTerminalElaboration, OnlyTheSignalsAModportListsAreTerminals) {
  const std::string kHead =
      std::string(kEveryKindOfMember) + "module m(Bus.mp p, output o);";
  EXPECT_TRUE(
      ElaboratesClean("interface Bus;\n"
                      "  wire w, x;\n"
                      "  function void t();\n"
                      "  endfunction\n"
                      "  modport mp(input w, import t);\n"
                      "endinterface\n"
                      "module m(Bus.mp p, output o);\n"
                      "  specify\n"
                      "    (p.w => o) = 5;\n"
                      "  endspecify\n"
                      "endmodule\n"
                      "module top;\n"
                      "  Bus b();\n"
                      "  wire o;\n"
                      "  m u(b, o);\n"
                      "endmodule\n"));
  for (const char* name : {"w", "t"}) {
    const std::string kTerminal = "p." + std::string(name);
    ExpectNoInterfaceSignal(PathIn(kHead, "(" + kTerminal + " => o) = 5;"),
                            "module path source '" + kTerminal + "'");
  }
}

TEST(SpecifyTerminalElaboration, ANameInAPortExpressionIsAPort) {
  const std::string kHead =
      "module m(.p(a), {b, c}, y); input a, b, c; output y; wire a;";
  EXPECT_TRUE(ElaboratesClean(PathIn(kHead, "(a, b *> y) = 5;")));
  EXPECT_TRUE(ElaboratesClean(PathIn(kHead, "$setup(a, posedge b, 5);")));
  ExpectPathReported(
      PathIn(kHead, "(y => y) = 5;"),
      "module path source 'y' must be connected to an input or inout port");
}

TEST(SpecifyTerminalElaboration, AnExternDeclarationsPortsAreTerminals) {
  const std::string kHead =
      "extern module m(input i, output o);\n"
      "module m(.*);";
  EXPECT_TRUE(ElaboratesClean(PathIn(kHead, "(i => o) = 5;")));
  ExpectPathReported(PathIn(kHead, "(o => o) = 5;"),
                     "module path source 'o' must be connected to an input or "
                     "inout port");
}

TEST(SpecifyTerminalElaboration, AConstantPathTerminalSelectIsAccepted) {
  const std::string kHead =
      "module m(input [3:0] a, output [3:0] y); specparam K = 1;";
  for (const char* path :
       {"(a[K] => y[0]) = 2;", "(a[0] => y[K]) = 2;", "(a[K:0] *> y[0]) = 2;",
        "(a[K+:2] *> y[1:0]) = 2;", "(a[0+:K] *> y[K-:1]) = 2;"}) {
    EXPECT_TRUE(ElaboratesClean(PathIn(kHead, path))) << path;
  }
}

TEST(SpecifyTerminalElaboration,
     DISABLED_ANonConstantPathTerminalSelectIsRejected) {
  const std::string kHead =
      "module m(input [3:0] a, output [3:0] y); integer i;";
  for (const char* path :
       {"(a[i] => y[0]) = 2;", "(a[0] => y[i]) = 2;", "(a[i] *> y[0]) = 2;",
        "(a[0] *> y[i]) = 2;", "(a[i:0] *> y[0]) = 2;", "(a[3:i] => y[0]) = 2;",
        "(a[i+:2] *> y[1:0]) = 2;", "(a[0+:i] *> y[1:0]) = 2;",
        "(a[1:0] *> y[i-:2]) = 2;"}) {
    EXPECT_TRUE(AnErrorStandsOnLine(PathIn(kHead, path), 3)) << path;
  }
}

}  // namespace
