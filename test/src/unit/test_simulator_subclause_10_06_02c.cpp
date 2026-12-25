#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

TEST(ForceReleaseSim, ForceOfAScalarNetKeepsItsWidth) {
  SimFixture f;
  auto* w = RunAndFindVar(
      "module t;\n"
      "  wire w;\n"
      "  logic a;\n"
      "  assign w = a;\n"
      "  initial begin\n"
      "    a = 1;\n"
      "    force w = 0;\n"
      "    #1;\n"
      "  end\n"
      "endmodule\n",
      f, "w");
  ASSERT_NE(w, nullptr);
  EXPECT_EQ(w->value.width, 1u);
  EXPECT_EQ(w->value.ToUint64(), 0u);
  EXPECT_TRUE(w->is_forced);
}

TEST(ForceReleaseSim, ForceOfAVectorVariableTruncatesToItsWidth) {
  SimFixture f;
  auto* q = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] q;\n"
      "  initial begin\n"
      "    force q = 8'hA5;\n"
      "    #1;\n"
      "  end\n"
      "endmodule\n",
      f, "q");
  ASSERT_NE(q, nullptr);
  EXPECT_EQ(q->value.width, 4u);
  EXPECT_EQ(q->value.ToUint64(), 0x5u);
}

TEST(ForceReleaseSim, ChildInstanceReleaseReresolvesFromTheInstancesDriver) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module M;\n"
      "  wire w;\n"
      "  int r, forced, released;\n"
      "  assign w = 1'b0;\n"
      "  initial begin\n"
      "    force w = 1'b1;\n"
      "    #1 forced = w;\n"
      "    release w;\n"
      "    #1 released = w;\n"
      "    r = forced * 10 + released;\n"
      "  end\n"
      "endmodule\n"
      "module top;\n"
      "  M m();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* r = f.ctx.FindVariable("m.r");
  ASSERT_NE(r, nullptr);
  EXPECT_EQ(r->value.ToUint64(), 10u);
}

TEST(ForceReleaseSim, ReleasedUndrivenNetAndNetArrayElementReadTheirDrivers) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  wire a;\n"
                       "  wire n[0:1];\n"
                       "  wire [3:0] v[2];\n"
                       "  wire s;\n"
                       "  assign n[1] = 1'b1;\n"
                       "  assign v[0] = 4'h3;\n"
                       "  assign s = n[0];\n"
                       "  initial begin\n"
                       "    force a = 1'b1;\n"
                       "    force n[0] = 1'b1;\n"
                       "    force v[0][3] = 1'b1;\n"
                       "    #1 $display(\"%b %b%b %b %h\", a, n[0], n[1], s, "
                       "v[0]);\n"
                       "    release a;\n"
                       "    release n[0];\n"
                       "    release v[0][3];\n"
                       "    #1 $display(\"%b %b%b %b %h\", a, n[0], n[1], s, "
                       "v[0]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 11 1 b\nz z1 z 3\n");
}

TEST(ForceReleaseSim, AnAssignAndAForceAreTwoHolds) {
  const char* src =
      "module t;\n"
      "  logic [7:0] d, p, q, r, s;\n"
      "  initial begin\n"
      "    d = 10;\n"
      "    assign p = d; force p = 99; release p; p = 55;\n"
      "    assign q = d; force q = 99; release q; force q = 77;\n"
      "    force r = 99; assign r = d;\n"
      "    force s = 99; deassign s; s = 1;\n"
      "    #1 d = 5;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "p"), 5u);
  EXPECT_EQ(RunAndGet(src, "q"), 77u);
  EXPECT_EQ(RunAndGet(src, "r"), 99u);
  EXPECT_EQ(RunAndGet(src, "s"), 99u);
}

TEST(ForceReleaseSim, ReleaseReevaluatesTheContinuousAssignment) {
  const char* src =
      "module t;\n"
      "  logic [7:0] src, x, seen;\n"
      "  assign x = src;\n"
      "  initial begin\n"
      "    src = 10;\n"
      "    #1 force x = 99;\n"
      "    #1 release x;\n"
      "    #1 seen = x;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "seen"), 10u);
}

TEST(ForceReleaseSim, ForcesOnDifferentBitsOfANetHoldTheirOwnBits) {
  const char* src =
      "module t;\n"
      "  wire [7:0] bus;\n"
      "  logic [7:0] s, a, b, c, d, e;\n"
      "  assign bus = s;\n"
      "  initial begin\n"
      "    s = 0;\n"
      "    force bus[3] = 1'b1;\n"
      "    force bus[5] = 1'b1;\n"
      "    #1 s = 8'h01;\n"
      "    #1 a = bus;\n"
      "    release bus[3];\n"
      "    #1 b = bus;\n"
      "    force bus[5] = 1'b0;\n"
      "    #1 c = bus;\n"
      "    force bus = 8'hAA;\n"
      "    #1 d = bus;\n"
      "    release bus;\n"
      "    #1 e = bus;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "a"), 0x29u);
  EXPECT_EQ(RunAndGet(src, "b"), 0x21u);
  EXPECT_EQ(RunAndGet(src, "c"), 0x01u);
  EXPECT_EQ(RunAndGet(src, "d"), 0xAAu);
  EXPECT_EQ(RunAndGet(src, "e"), 0x01u);
}

TEST(ForceReleaseSim, ReleasingAConcatenationRestoresANetBitSelect) {
  const char* src =
      "module t;\n"
      "  wire w;\n"
      "  wire [7:0] bus;\n"
      "  logic [7:0] a, b;\n"
      "  assign w = 1'b0;\n"
      "  assign bus = 8'h55;\n"
      "  initial begin\n"
      "    #1 force {w, bus[3]} = 2'b11;\n"
      "    #1 a = bus;\n"
      "    release {w, bus[3]};\n"
      "    #1 b = bus;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "a"), 0x5Du);
  EXPECT_EQ(RunAndGet(src, "b"), 0x55u);
}

TEST(ForceReleaseSim, ForcedSwitchGroupMemberKeepsItsForce) {
  const char* src =
      "module t;\n"
      "  wire a, b, q; wire [1:0] p; logic c = 1;\n"
      "  tranif1 (a, b, c);\n"
      "  tranif1 (p[0], q, c);\n"
      "  logic r, s, z0;\n"
      "  initial begin\n"
      "    force a = 1'b1;\n"
      "    force p[1] = 1'b1;\n"
      "    #1 c = 0;\n"
      "    #1 begin r = a; s = p[1]; z0 = (p[0] === 1'bz); end\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "r"), 1u);
  EXPECT_EQ(RunAndGet(src, "s"), 1u);
  EXPECT_EQ(RunAndGet(src, "z0"), 1u);
}

TEST(ForceReleaseSim, AnAssignmentWithinAnExpressionKeepsTheForce) {
  const char* src =
      "module t;\n"
      "  logic [7:0] y, r;\n"
      "  initial begin\n"
      "    force y = 8'h11;\n"
      "    if ((y = 8'h55)) r = y;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "y"), 0x11u);
  EXPECT_EQ(RunAndGet(src, "r"), 0x11u);
}

TEST(ForceReleaseSim, AScannedNumberKeepsTheForceOnAReg) {
  const char* src =
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    force x = 8'h11;\n"
      "    void'($sscanf(\"44\", \"%h\", x));\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "x"), 0x11u);
}

TEST(ForceReleaseSim, AScannedNumberKeepsTheForceOnAnInt) {
  const char* src =
      "module t;\n"
      "  int k;\n"
      "  initial begin\n"
      "    force k = 5;\n"
      "    void'($sscanf(\"9\", \"%d\", k));\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "k"), 5u);
}

TEST(ForceReleaseSim, WhatASystemCallStoresWaitsForTheRelease) {
  for (const char* call :
       {"$swrite(s, \"%s\", \"CD\")", "$swriteh(s, 8'hab)",
        "$sformat(s, \"%s\", \"AB\")", "void'($sscanf(\"AB\", \"%s\", s))",
        "void'($sscanf(\"AB\", \"%c\", s))",
        "void'($sscanf(\"AB\", \"%m\", s))",
        "void'($value$plusargs(\"N=%s\", s))",
        "void'($value$plusargs(\"N=%d\", s))"}) {
    SimFixture f;
    f.ctx.AddPlusArg("N=12");
    std::string out = RunCapture(std::string("module t;\n"
                                             "  logic [63:0] s;\n"
                                             "  initial begin\n"
                                             "    force s = 64'h11;\n"
                                             "    ") +
                                     call +
                                     ";\n"
                                     "    $display(\"%0h\", s);\n"
                                     "    release s;\n"
                                     "    " +
                                     call +
                                     ";\n"
                                     "    $display(\"%0d\", s === 64'h11);\n"
                                     "  end\n"
                                     "endmodule\n",
                                 f);
    EXPECT_EQ(out, "11\n0\n") << call;
  }
}

TEST(ForceReleaseSim, ACastIntoAForcedVariableWaitsForTheRelease) {
  for (const char* casts :
       {"void'($cast(v, 8'h33)); void'($cast(m[1], 8'h33)); "
        "void'($cast(e, 8'h33));\n",
        "$cast(v, 8'h33); $cast(m[1], 8'h33); $cast(e, 8'h33);\n"}) {
    SimFixture f;
    std::string out =
        RunCapture(std::string("module t;\n"
                               "  typedef enum bit [7:0] {A = 8'h11,\n"
                               "                          B = 8'h33} e_t;\n"
                               "  logic [7:0] v, m[2];\n"
                               "  e_t e;\n"
                               "  initial begin\n"
                               "    force v = 8'h11;\n"
                               "    force m[1] = 8'h11;\n"
                               "    force e = A;\n"
                               "    ") +
                       casts +
                       "    $display(\"%h %h %h\", v, m[1], e);\n"
                       "    release v; release m[1]; release e;\n"
                       "    $display(\"%h %h %h\", v, m[1], e);\n"
                       "    " +
                       casts +
                       "    $display(\"%h %h %h\", v, m[1], e);\n"
                       "  end\n"
                       "endmodule\n",
                   f);
    EXPECT_EQ(out, "11 11 11\n11 11 11\n33 33 33\n") << casts;
    EXPECT_FALSE(f.diag.HasErrors()) << casts;
  }
}

TEST(ForceReleaseSim, TextForAForcedStringWaitsForTheRelease) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s;\n"
      "  initial begin\n"
      "    force s = \"zz\";\n"
      "    $sformat(s, \"%s\", \"AB\");\n"
      "    $display(s);\n"
      "    release s;\n"
      "    $sformat(s, \"%s\", \"AB\");\n"
      "    $display(s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "zz\nAB\n");
}

TEST(ForceReleaseSim, ACharacterWriteOrAStringMethodWaitsForTheRelease) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s = \"ab\", e[2];\n"
      "  initial begin\n"
      "    e[1] = \"cd\";\n"
      "    force s = \"zz\"; force e[1] = \"yy\";\n"
      "    s[0] = \"A\"; e[1][0] = \"B\"; s.putc(1, \"C\");\n"
      "    $display(\"%s %s\", s, e[1]);\n"
      "    s.itoa(7); $display(\"%s\", s);\n"
      "    s.hextoa(10); $display(\"%s\", s);\n"
      "    s.octtoa(8); $display(\"%s\", s);\n"
      "    s.bintoa(2); $display(\"%s\", s);\n"
      "    s.realtoa(1.5); $display(\"%s\", s);\n"
      "    release s; release e[1];\n"
      "    s[0] = \"A\"; e[1][0] = \"B\"; s.putc(1, \"C\");\n"
      "    $display(\"%s %s\", s, e[1]);\n"
      "    s.itoa(7); $display(\"%s\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "zz yy\nzz\nzz\nzz\nzz\nzz\nAC By\n7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ForceReleaseSim, AStringHeldByAForceOrAnAssignTakesAnyLength) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  string s = \"ab\", a = \"cd\", src = \"first\", e[2];\n"
                 "  initial begin\n"
                 "    force s = \"longer\"; force e[1] = \"element\";\n"
                 "    assign a = \"assigned\";\n"
                 "    $display(\"%s %s %s\", s, e[1], a);\n"
                 "    force s = src; assign a = {src, \"?\"};\n"
                 "    #1 src = \"second one\";\n"
                 "    #1 $display(\"%s %s\", s, a);\n"
                 "    src = \"\";\n"
                 "    #1 $display(\"[%s] %s\", s, a);\n"
                 "    release s; release e[1]; deassign a;\n"
                 "    src = \"zz\"; s = \"free\";\n"
                 "    #1 $display(\"%s %s %s\", s, a, e[1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "longer element assigned\n"
      "second one second one?\n"
      "[] ?\n"
      "free ? element\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ForceReleaseSim, AForceOrAnAssignConvertsBetweenRealAndInteger) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  real r = 0.0, x = 1.5, ra[2];\n"
                       "  int i = 0, n = 3;\n"
                       "  initial begin\n"
                       "    force r = 3; force i = 2.5;\n"
                       "    force ra[1] = 2.25;\n"
                       "    $display(\"%.2f %0d %.2f\", r, i, ra[1]);\n"
                       "    force r = n; force i = x; force ra[1] = n;\n"
                       "    #1 n = 7; x = -2.5;\n"
                       "    #1 $display(\"%.2f %0d %.2f\", r, i, ra[1]);\n"
                       "    release r; release i;\n"
                       "    assign r = n; assign i = x;\n"
                       "    #1 n = 4; x = 0.5;\n"
                       "    #1 $display(\"%.2f %0d\", r, i);\n"
                       "    force r = 9; force i = 9.5;\n"
                       "    $display(\"%.2f %0d\", r, i);\n"
                       "    release r; release i;\n"
                       "    #1 $display(\"%.2f %0d\", r, i);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3.00 3 2.25\n"
            "7.00 -3 7.00\n"
            "4.00 1\n"
            "9.00 10\n"
            "4.00 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ForceReleaseSim, AForcedElementKeepsItsValueWhateverFillsItsArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int a [2], b [2] = '{30, 40}, c [2] = '{50, 60};\n"
                       "  int q [$] = '{70, 80};\n"
                       "  byte s [2];\n"
                       "  logic x = 1'bx;\n"
                       "  initial begin\n"
                       "    force a[1] = 7; force s[1] = 8'h5a;\n"
                       "    a = {10, 11}; $write(\"%0d %0d \", a[0], a[1]);\n"
                       "    a = '{20, 21}; $write(\"%0d %0d \", a[0], a[1]);\n"
                       "    a = b; $write(\"%0d %0d \", a[0], a[1]);\n"
                       "    a[0:1] = c[0:1]; $write(\"%0d %0d \", a[0], "
                       "a[1]);\n"
                       "    a = q; $write(\"%0d %0d \", a[0], a[1]);\n"
                       "    a = x ? b : b; $display(\"%0d %0d\", a[0], a[1]);\n"
                       "    s = \"AB\"; $write(\"%h %h \", s[0], s[1]);\n"
                       "    s = {>>{16'h4344}};\n"
                       "    $display(\"%h %h\", s[0], s[1]);\n"
                       "    release a[1]; release s[1];\n"
                       "    $display(\"%0d %h\", a[1], s[1]);\n"
                       "    a = {90, 91}; s = \"EF\";\n"
                       "    $display(\"%0d %0d %h %h\", a[0], a[1], s[0], "
                       "s[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "10 7 20 7 30 7 50 7 70 7 30 7\n"
            "41 5a 43 5a\n"
            "7 5a\n"
            "90 91 45 46\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ForceReleaseSim, AnElementReleasedBeforeANonblockingUpdateTakesItsValue) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int a [2] = '{1, 2}, b [2] = '{3, 4};\n"
                       "  initial begin\n"
                       "    force a[1] = 7;\n"
                       "    a <= b;\n"
                       "    release a[1];\n"
                       "    $display(\"%0d %0d\", a[0], a[1]);\n"
                       "    #1 $display(\"%0d %0d\", a[0], a[1]);\n"
                       "    force a[1] = 8;\n"
                       "    a <= '{5, 6};\n"
                       "    #1 $display(\"%0d %0d\", a[0], a[1]);\n"
                       "    a <= {9, 10};\n"
                       "    release a[1];\n"
                       "    #1 $display(\"%0d %0d\", a[0], a[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 7\n"
            "3 4\n"
            "5 8\n"
            "9 10\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ForceReleaseSim, AForcedStringKeepsItsTextWhileAStreamFillsItsArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  string e [2];\n"
                       "  initial begin\n"
                       "    force e[1] = \"held\";\n"
                       "    e = {>>{24'h616263}};\n"
                       "    $display(\"[%s] [%s]\", e[0], e[1]);\n"
                       "    release e[1];\n"
                       "    $display(\"[%s]\", e[1]);\n"
                       "    e = {>>{16'h4142}};\n"
                       "    $display(\"[%s] [%s]\", e[0], e[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "[abc] [held]\n[held]\n[AB] []\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
