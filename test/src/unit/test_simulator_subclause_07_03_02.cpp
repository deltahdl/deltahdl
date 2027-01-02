#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(TaggedUnionSimulation, TaggedAssignment_SetsTagAndValue) {
  auto v = RunAndGet(
      "module t;\n"
      "  typedef union tagged { void Invalid; int Valid; } VInt;\n"
      "  VInt u;\n"
      "  int result;\n"
      "  initial begin\n"
      "    u = tagged Valid 42;\n"
      "    result = u.Valid;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 42u);
}

TEST(TaggedUnionSimulation, TaggedAssignment_OverwriteTag) {
  auto v = RunAndGet(
      "module t;\n"
      "  typedef union tagged { int A; int B; } U;\n"
      "  U u;\n"
      "  int result;\n"
      "  initial begin\n"
      "    u = tagged A 10;\n"
      "    u = tagged B 20;\n"
      "    result = u.B;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 20u);
}

TEST(TaggedUnionSimulation, VoidMemberTaggedAssignment) {
  auto v = RunAndGet(
      "module t;\n"
      "  typedef union tagged { void Invalid; int Valid; } VInt;\n"
      "  VInt u;\n"
      "  int result;\n"
      "  initial begin\n"
      "    u = tagged Invalid;\n"
      "    u = tagged Valid 99;\n"
      "    result = u.Valid;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 99u);
}

TEST(TaggedUnionSimulation, MismatchedMemberReadIsUnknownFromRealSource) {
  SimFixture f;
  auto* result = RunAndFindVar(
      "module t;\n"
      "  typedef union tagged { int A; int B; } U;\n"
      "  U u;\n"
      "  int result;\n"
      "  initial begin\n"
      "    u = tagged A 42;\n"
      "    result = $isunknown(u.B);\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(result, nullptr);
  EXPECT_EQ(result->value.ToUint64(), 1u);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 'B' of tagged "
                            "union 'u' which currently has tag 'A'",
                            7, "11.9"));
}

TEST(TaggedUnionSimulation, MatchingMemberReadIsKnownFromRealSource) {
  auto known = RunAndGet(
      "module t;\n"
      "  typedef union tagged { int A; int B; } U;\n"
      "  U u;\n"
      "  int result;\n"
      "  initial begin\n"
      "    u = tagged A 42;\n"
      "    result = $isunknown(u.A);\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(known, 0u);
}

TEST(TaggedUnionSimulation, PackedTaggedUnionBitsIsTagPlusMaxMember) {
  auto v = RunAndGet(
      "module t;\n"
      "  typedef union tagged packed { void Invalid; bit [31:0] Valid; } "
      "VInt;\n"
      "  VInt u;\n"
      "  int result;\n"
      "  initial begin\n"
      "    result = $bits(VInt);\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 33u);
}

TEST(TaggedUnionSimulation, PackedTaggedUnionRetagRewritesTagBits) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  union tagged packed { bit [6:0] v1; bit [6:0] v2; } "
                       "un;\n"
                       "  initial begin\n"
                       "    un = tagged v2 (10);\n"
                       "    un = tagged v1 (85);\n"
                       "    $display(\"%b\", un);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "01010101\n");
}

TEST(TaggedUnionSimulation, UnpackedTaggedUnionBitsHasNoTagBits) {
  auto v = RunAndGet(
      "module t;\n"
      "  typedef union tagged { void Invalid; bit [31:0] Valid; } VInt;\n"
      "  VInt u;\n"
      "  int result;\n"
      "  initial begin\n"
      "    result = $bits(VInt);\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 32u);
}

TEST(TaggedUnionSimulation, FourStateMemberAfterTwoStateMemberKeepsZ) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef union tagged { bit [3:0] A; logic [3:0] B; } "
                       "U;\n"
                       "  typedef union tagged { logic [3:0] A; logic [3:0] B; "
                       "} W;\n"
                       "  U u; W w;\n"
                       "  initial begin\n"
                       "    u = tagged B (4'b1z01);\n"
                       "    w = tagged B (4'b1z01);\n"
                       "    $display(\"%b %b\", u.B, w.B);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1z01 1z01\n");
}

TEST(TaggedUnionSimulation, TwoStateMemberBesideFourStateMemberDropsZ) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef union tagged { bit [3:0] A; logic [3:0] B; } "
                       "U;\n"
                       "  U u;\n"
                       "  initial begin\n"
                       "    u = tagged B (4'b1z01);\n"
                       "    u = tagged A (4'b1z01);\n"
                       "    $display(\"%b\", u.A);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1001\n");
}

TEST(TaggedUnionSimulation, BlockLocalUnionKeepsFourStateMemberZ) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef union tagged { bit [3:0] A; logic [3:0] B; } "
                       "U;\n"
                       "  initial begin : blk\n"
                       "    U bu;\n"
                       "    bu = tagged B (4'b1z01);\n"
                       "    $display(\"%b\", bu.B);\n"
                       "    bu = tagged A (4'b1z01);\n"
                       "    $display(\"%b\", bu.A);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1z01\n1001\n");
}

TEST(TaggedUnionSimulation, UnionLedByTwoStateMemberStartsAtZero) {
  SimFixture f;
  auto* u = RunAndFindVar(
      "module t;\n"
      "  typedef union tagged { bit [3:0] A; logic [3:0] B; } U;\n"
      "  U u;\n"
      "endmodule\n",
      f, "u");
  ASSERT_NE(u, nullptr);
  EXPECT_TRUE(u->value.IsKnown());
  EXPECT_EQ(u->value.ToUint64(), 0u);
}

TEST(TaggedUnionSimulation, NestedTaggedValuePrintsInnerTag) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef union tagged {\n"
                       "    struct { bit [4:0] reg1, reg2, regd; } Add;\n"
                       "    union tagged { bit [9:0] JmpU; bit [9:0] JmpV; } "
                       "Jmp;\n"
                       "  } Instr;\n"
                       "  Instr instr;\n"
                       "  initial begin\n"
                       "    instr = tagged Jmp (tagged JmpV 10);\n"
                       "    $display(\"%p\", instr);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{Jmp:'{JmpV:10}}\n");
}

TEST(TaggedUnionSimulation, NestedTaggedValueMatchesInnerTagPattern) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef union tagged {\n"
                       "    struct { bit [4:0] reg1, reg2, regd; } Add;\n"
                       "    union tagged { bit [9:0] JmpU; bit [9:0] JmpV; } "
                       "Jmp;\n"
                       "  } Instr;\n"
                       "  Instr instr;\n"
                       "  initial begin\n"
                       "    instr = tagged Jmp (tagged JmpV 10);\n"
                       "    case (instr) matches\n"
                       "      tagged Jmp (tagged JmpU .u): $display(\"u=%0d\", "
                       "u);\n"
                       "      tagged Jmp (tagged JmpV .v): $display(\"v=%0d\", "
                       "v);\n"
                       "      default: $display(\"none\");\n"
                       "    endcase\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "v=10\n");
}

TEST(TaggedUnionSimulation, CopyingAUnionCopiesItsNestedTags) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef union tagged {\n"
                       "    struct { bit [4:0] reg1, reg2, regd; } Add;\n"
                       "    union tagged { bit [9:0] JmpU; bit [9:0] JmpV; } "
                       "Jmp;\n"
                       "  } Instr;\n"
                       "  Instr a, b;\n"
                       "  initial begin\n"
                       "    a = tagged Jmp (tagged JmpV 10);\n"
                       "    b = tagged Jmp (tagged JmpU 3);\n"
                       "    b = a;\n"
                       "    $display(\"%p\", b);\n"
                       "    case (b) matches\n"
                       "      tagged Jmp (tagged JmpU .u): $display(\"u=%0d\", "
                       "u);\n"
                       "      tagged Jmp (tagged JmpV .v): $display(\"v=%0d\", "
                       "v);\n"
                       "      default: $display(\"none\");\n"
                       "    endcase\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{Jmp:'{JmpV:10}}\nv=10\n");
}

TEST(TaggedUnionSimulation, CopyingAUnionWithAStructMemberCopiesItsTag) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef union tagged {\n"
                       "    struct { bit [4:0] reg1, reg2, regd; } Add;\n"
                       "    union tagged { bit [9:0] JmpU; bit [9:0] JmpV; } "
                       "Jmp;\n"
                       "  } Instr;\n"
                       "  Instr c, d;\n"
                       "  initial begin\n"
                       "    c = tagged Add '{5'd1, 5'd2, 5'd3};\n"
                       "    d = tagged Jmp (tagged JmpU 3);\n"
                       "    d = c;\n"
                       "    case (d) matches\n"
                       "      tagged Add '{.r1, .r2, .rd}: $display(\"%0d\", "
                       "r1 + r2 + rd);\n"
                       "      default: $display(\"none\");\n"
                       "    endcase\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "6\n");
}

TEST(TaggedUnionSimulation, RealMemberHoldsItsReal) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  typedef union tagged { real R; int I; } U;\n"
                      "  U u;\n"
                      "  int n;\n"
                      "  initial begin\n"
                      "    u = tagged R 2.5;\n"
                      "    n = int'(u.R * 4);\n"
                      "    u = tagged R 3;\n"
                      "    n = n * 100 + int'(u.R * 4);\n"
                      "  end\n"
                      "endmodule\n",
                      "n"),
            1012u);
}

TEST(TaggedUnionSimulation, RealMemberInitializerHoldsItsReal) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  typedef union tagged { real R; int I; } U;\n"
                      "  U u = tagged R 2.5;\n"
                      "  int n;\n"
                      "  initial n = int'(u.R * 4);\n"
                      "endmodule\n",
                      "n"),
            10u);
}

TEST(TaggedUnionSimulation, RealMemberHoldsItsRealOnEveryWritePath) {
  EXPECT_EQ(
      RunAndGet("module t;\n"
                "  typedef union tagged { real R; int I; } U;\n"
                "  U u;\n"
                "  int n;\n"
                "  function automatic int f();\n"
                "    U w = tagged R 2.5;\n"
                "    return int'(w.R * 4);\n"
                "  endfunction\n"
                "  initial begin : b\n"
                "    automatic U v = tagged R 0.5;\n"
                "    u <= tagged R 2.5;\n"
                "    #1 n = int'(u.R * 4) * 100 + f() * 10 + int'(v.R * 4);\n"
                "  end\n"
                "endmodule\n",
                "n"),
      1102u);
}

TEST(TaggedUnionSimulation,
     DISABLED_TagSurvivesInitializersHierarchicalReadsAndPropertyCopies) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("typedef union tagged { void N; int V; } T;\n"
                 "class C;\n  T p;\n"
                 "  union tagged { void N; int V; } q;\nendclass\n"
                 "interface ifc;\n  T u = tagged N;\n  T w;\nendinterface\n"
                 "module t;\n"
                 "  if (1) begin : g\n"
                 "    T u = tagged N;\n    T w = tagged V 4;\n    int r;\n"
                 "    initial #1 r = u matches tagged N ? 1 : 0;\n"
                 "  end\n"
                 "  function automatic int f();\n"
                 "    union tagged { void N; int V; } l = tagged N;\n"
                 "    return l matches tagged N ? 1 : 0;\n"
                 "  endfunction\n"
                 "  C c = new;\n  ifc i();\n  T x;\n"
                 "  initial begin\n"
                 "    c.p = tagged N;\n    c.q = tagged N;\n"
                 "    x = c.p;\n    i.w = tagged N;\n"
                 "    #2;\n"
                 "    $display(\"%0d %0d %0d %0d\", g.r, "
                 "g.u matches tagged N ? 1 : 0, "
                 "g.w matches tagged V .v ? 1 : 0, f());\n"
                 "    $display(\"%0d %0d %0d %0d\", "
                 "x matches tagged N ? 1 : 0, c.q matches tagged N ? 1 : 0, "
                 "i.u matches tagged N ? 1 : 0, "
                 "i.w matches tagged N ? 1 : 0);\n"
                 "  end\nendmodule\n",
                 f),
      "1 1 1 1\n1 1 1 1\n");
}

constexpr char kPackedInstr[] =
    "  typedef union tagged packed {\n"
    "    struct packed { bit [4:0] reg1, reg2, regd; } Add;\n"
    "    union tagged packed {\n"
    "      bit [9:0] JmpU;\n"
    "      struct packed { bit [1:0] cc; bit [9:0] addr; } JmpC;\n"
    "    } Jmp;\n"
    "  } Instr;\n"
    "  typedef union tagged packed { void Invalid; int Valid; } VInt;\n";

TEST(TaggedUnionSimulation, PackedInstrAndVIntAreTagPlusWidestMember) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::string("module t;\n") + kPackedInstr +
                           "  initial $display(\"%0d %0d\", $bits(Instr), "
                           "$bits(VInt));\n"
                           "endmodule\n",
                       f),
            "16 33\n");
}

TEST(TaggedUnionSimulation, AddInstructionHasTagZeroAboveItsRegisters) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::string("module t;\n") + kPackedInstr +
                           "  Instr i;\n"
                           "  bit [15:0] w;\n"
                           "  initial begin\n"
                           "    i = tagged Add '{5'd1, 5'd2, 5'd3};\n"
                           "    w = 16'(i);\n"
                           "    $display(\"%b %b\", w[15], w[14:0]);\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "0 000010001000011\n");
}

TEST(TaggedUnionSimulation, DISABLED_JumpInstructionsCarryOuterAndInnerTags) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::string("module t;\n") + kPackedInstr +
                           "  Instr i;\n"
                           "  bit [15:0] w;\n"
                           "  initial begin\n"
                           "    i = tagged Jmp (tagged JmpU 10'h155);\n"
                           "    w = 16'(i);\n"
                           "    $display(\"%b %b %h\", w[15], w[12], w[9:0]);\n"
                           "    i = tagged Jmp (tagged JmpC '{2'b10, "
                           "10'h2AA});\n"
                           "    w = 16'(i);\n"
                           "    $display(\"%b %b %b %h\", w[15], w[12], "
                           "w[11:10], w[9:0]);\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "1 0 155\n1 1 10 2aa\n");
}

TEST(TaggedUnionSimulation, DISABLED_PackedVIntCarriesItsTagAtTheMsb) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::string("module t;\n") + kPackedInstr +
                           "  VInt v;\n"
                           "  bit [32:0] w;\n"
                           "  initial begin\n"
                           "    v = tagged Valid 5;\n"
                           "    w = 33'(v);\n"
                           "    $display(\"%h\", w);\n"
                           "    v = tagged Invalid;\n"
                           "    w = 33'(v);\n"
                           "    $display(\"%b\", w[32]);\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "100000005\n0\n");
}

TEST(TaggedUnionSimulation, DISABLED_PackedTagReadsTheSameEveryWay) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  union tagged packed { bit [6:0] v1; bit [6:0] v2; } "
                       "u;\n"
                       "  bit [7:0] a, c;\n"
                       "  initial begin\n"
                       "    u = tagged v2 (10);\n"
                       "    a = u;\n"
                       "    c = 8'(u);\n"
                       "    $display(\"%b %b %b %b\", u, a, c, u[7]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "10001010 10001010 10001010 1\n");
}

constexpr const char* kUnionInAStructure =
    "  typedef union tagged { int X; int Y; } in_t;\n"
    "  typedef struct { int n; in_t u; } rec_t;\n"
    "  typedef union tagged { int Plain; rec_t Rec; } out_t;\n";

TEST(TaggedUnionSimulation, AMatchReachesTheTagInsideTheValidMember) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(std::string("module t;\n") + kUnionInAStructure +
                     "  out_t v;\n"
                     "  initial begin\n"
                     "    v = tagged Rec '{1, tagged Y 2};\n"
                     "    case (v) matches\n"
                     "      tagged Rec '{.n, tagged X .x}:\n"
                     "        $display(\"n=%0d x=%0d\", n, x);\n"
                     "      tagged Rec '{.n, tagged Y .y}:\n"
                     "        $display(\"n=%0d y=%0d\", n, y);\n"
                     "      default: $display(\"none\");\n"
                     "    endcase\n"
                     "    if (v matches tagged Rec .r) $display(\"%p\", r);\n"
                     "  end\n"
                     "endmodule\n",
                 f),
      "n=1 y=2\n'{n:1, u:'{Y:2}}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(TaggedUnionSimulation, AReadPastTheTagOfAStructuresMemberIsReported) {
  SimFixture f;
  const std::string kSrc = std::string("module t;\n") + kUnionInAStructure +
                           "  rec_t s;\n"
                           "  int k;\n"
                           "  initial begin\n"
                           "    s = '{1, tagged Y 2};\n"
                           "    k = s.u.Y;\n"
                           "    k = s.u.X;\n"
                           "  end\n"
                           "endmodule\n";
  RunCapture(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 'X' of tagged "
                            "union 's.u' which currently has tag 'Y'",
                            LineHolding(kSrc, "k = s.u.X"), "11.9"));
}

TEST(TaggedUnionSimulation, APatternThatLeavesOutATaggedUnionIsReported) {
  SimFixture f;
  const std::string kSrc = std::string("module t;\n") + kUnionInAStructure +
                           "  rec_t s;\n"
                           "  initial s = '{n: 3};\n"
                           "endmodule\n";
  RunCapture(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "member 'u' not covered by assignment pattern",
                            LineHolding(kSrc, "'{n: 3}"), "10.9.2"));
}

TEST(TaggedUnionInsideAProperty, KeepsItsTag) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  typedef union tagged { int n; int b; } ut;
  typedef struct { ut u; int k; } holder;
  class C;
    holder h;
    ut w;
    function void set();
      h.u = tagged b 6;
    endfunction
    function int get();
      if (h.u matches tagged b .v) return v;
      return 0;
    endfunction
  endclass
  class D;
    C c;
  endclass
  C c;
  D d;
  initial begin
    c = new;
    c.h.u = tagged n 5;
    if (c.h.u matches tagged n .v) $write("%0d ", v);
    if (c.h.u matches tagged b .v) $display("%0d", v);
    else $display("none");
    c.set();
    if (c.h.u matches tagged b .v) $write("%0d ", v);
    $display("%0d", c.get());
    d = new;
    d.c = c;
    d.c.w = tagged n 7;
    if (d.c.w matches tagged n .v) $write("%0d ", v);
    if (d.c.w matches tagged b .v) $display("%0d", v);
    else $display("none");
  end
endmodule
)",
                       f),
            "5 none\n"
            "6 6\n"
            "7 none\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TaggedUnionInsideAProperty, IsPrintedByItsTag) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  typedef union tagged { int n; int b; } ut;
  typedef struct { ut u; int k; } holder;
  class C;
    holder h;
  endclass
  C c;
  string s, all;
  function bit shows(string part);
    for (int i = 0; i + part.len() <= s.len(); i++)
      if (s.substr(i, i + part.len() - 1) == part) return 1;
    return 0;
  endfunction
  initial begin
    c = new;
    c.h.u = tagged n 5;
    all = $sformatf("%p", c.h.u);
    foreach (all[i]) if (all[i] > " ") s = {s, all[i]};
    $display("%0d %0d", shows("n:"), shows("b:"));
  end
endmodule
)",
                       f),
            "1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
