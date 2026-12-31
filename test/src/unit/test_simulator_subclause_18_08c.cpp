#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string RunSrc(const std::string& src) {
  SimFixture f;
  return RunCapture(src, f);
}

std::string InModule(const std::string& classes, const std::string& body) {
  return classes +
         "module t;\n"
         "  initial begin\n" +
         body +
         "  end\n"
         "endmodule\n";
}

TEST(RandModeCases, ARandcVariableStartsActiveAndQueriesZeroWhenOff) {
  EXPECT_EQ(RunSrc(InModule("class C;\n"
                            "  randc bit [3:0] k;\n"
                            "endclass\n",
                            "    static C c = new;\n"
                            "    $display(\"%0d\", c.k.rand_mode());\n"
                            "    c.k.rand_mode(0);\n"
                            "    $display(\"%0d\", c.k.rand_mode());\n")),
            "1\n0\n");
}

TEST(RandModeCases, ARandMemberOfARandStructureStartsActive) {
  EXPECT_EQ(RunSrc(InModule("class C;\n"
                            "  rand struct { rand bit [3:0] a; } s;\n"
                            "endclass\n",
                            "    static C c = new;\n"
                            "    $display(\"%0d\", c.s.a.rand_mode());\n")),
            "1\n");
}

TEST(RandModeCases, DISABLED_AQueryThroughTheImplicitThisSeesAnActiveVariable) {
  EXPECT_EQ(RunSrc(InModule("class C;\n"
                            "  rand bit [3:0] x;\n"
                            "  function int q();\n"
                            "    return x.rand_mode();\n"
                            "  endfunction\n"
                            "endclass\n",
                            "    static C c = new;\n"
                            "    $display(\"%0d\", c.q());\n"
                            "    c.x.rand_mode(0);\n"
                            "    $display(\"%0d\", c.q());\n")),
            "1\n0\n");
}

TEST(RandModeCases, TheObjectCallLeavesAnInnerObjectsVariablesActive) {
  EXPECT_EQ(RunSrc(InModule("class In;\n"
                            "  rand bit [3:0] x;\n"
                            "endclass\n"
                            "class Out;\n"
                            "  rand In r = new;\n"
                            "endclass\n",
                            "    static Out h = new;\n"
                            "    h.rand_mode(0);\n"
                            "    $display(\"%0d %0d\", h.r.rand_mode(), "
                            "h.r.x.rand_mode());\n")),
            "0 1\n");
}

std::string OnOff(const std::string& set_off, const std::string& set_on) {
  return InModule(
      "class C;\n"
      "  rand bit [3:0] x;\n"
      "endclass\n",
      "    static C c = new;\n"
      "    automatic bit [1:0] v;\n"
      "    " +
          set_off +
          "\n"
          "    $display(\"%0d\", c.x.rand_mode());\n"
          "    " +
          set_on +
          "\n"
          "    $display(\"%0d\", c.x.rand_mode());\n");
}

TEST(RandModeCases, DISABLED_AnOnOffOfTwoOrThreeIsTruncatedToABit) {
  EXPECT_EQ(RunSrc(OnOff("c.x.rand_mode(2);", "c.x.rand_mode(3);")), "0\n1\n");
}

TEST(RandModeCases, DISABLED_AnObjectOnOffOfTwoOrThreeIsTruncatedToABit) {
  EXPECT_EQ(RunSrc(OnOff("c.rand_mode(2);", "c.rand_mode(3);")), "0\n1\n");
}

TEST(RandModeCases, AnOnOffGivenAsAVariableSetsTheMode) {
  EXPECT_EQ(RunSrc(OnOff("begin v = 0; c.x.rand_mode(v); end",
                         "begin v = 1; c.x.rand_mode(v); end")),
            "0\n1\n");
}

TEST(RandModeCases, TheObjectCallThroughADerivedHandleReachesTheBase) {
  EXPECT_EQ(RunSrc(InModule("class B;\n"
                            "  rand bit [3:0] a;\n"
                            "endclass\n"
                            "class D extends B;\n"
                            "  rand bit [3:0] b;\n"
                            "endclass\n",
                            "    static D d = new;\n"
                            "    d.rand_mode(0);\n"
                            "    $display(\"%0d %0d\", d.a.rand_mode(), "
                            "d.b.rand_mode());\n")),
            "0 0\n");
}

std::string ArrayModes(const std::string& decl, const std::string& fill,
                       const std::string& off) {
  return InModule("class C;\n" + decl + "endclass\n",
                  "    static C c = new;\n" + fill + "    " + off +
                      "\n"
                      "    $display(\"%0d %0d %0d\", c.v[0].rand_mode(), "
                      "c.v[1].rand_mode(), c.v[2].rand_mode());\n");
}

TEST(RandModeCases, AQueueElementNamedByItsIndexAloneTurnsOff) {
  EXPECT_EQ(
      RunSrc(ArrayModes("  rand bit [3:0] v[$];\n", "    c.v = '{1, 2, 3};\n",
                        "c.v[1].rand_mode(0);")),
      "1 0 1\n");
}

TEST(RandModeCases, AnAssociativeElementNamedByItsIndexAloneTurnsOff) {
  EXPECT_EQ(RunSrc(ArrayModes("  rand bit [3:0] v[int];\n",
                              "    c.v[0] = 1; c.v[1] = 2; c.v[2] = 3;\n",
                              "c.v[1].rand_mode(0);")),
            "1 0 1\n");
}

TEST(RandModeCases, AWholeDynamicArrayTurnsEveryElementOff) {
  EXPECT_EQ(RunSrc(ArrayModes("  rand bit [3:0] v[];\n", "    c.v = new[3];\n",
                              "c.v.rand_mode(0);")),
            "0 0 0\n");
}

TEST(RandModeCases, AWholeQueueTurnsEveryElementOff) {
  EXPECT_EQ(RunSrc(ArrayModes("  rand bit [3:0] v[$];\n",
                              "    c.v = '{1, 2, 3};\n", "c.v.rand_mode(0);")),
            "0 0 0\n");
}

TEST(RandModeCases, AWholeAssociativeArrayTurnsEveryElementOff) {
  EXPECT_EQ(RunSrc(ArrayModes("  rand bit [3:0] v[int];\n",
                              "    c.v[0] = 1; c.v[1] = 2; c.v[2] = 3;\n",
                              "c.v.rand_mode(0);")),
            "0 0 0\n");
}

TEST(RandModeCases, AWholeStructureTurnsEveryMemberOff) {
  EXPECT_EQ(RunSrc(InModule("class C;\n"
                            "  rand struct { rand bit [3:0] a, b; } s;\n"
                            "endclass\n",
                            "    static C c = new;\n"
                            "    static int held = 0;\n"
                            "    c.s.a = 5;\n"
                            "    c.s.b = 9;\n"
                            "    c.s.rand_mode(0);\n"
                            "    repeat (16) begin\n"
                            "      void'(c.randomize());\n"
                            "      if (c.s.a == 5 && c.s.b == 9) held++;\n"
                            "    end\n"
                            "    $display(\"%0d %0d %0d\", held, "
                            "c.s.a.rand_mode(), c.s.b.rand_mode());\n")),
            "16 0 0\n");
}

TEST(RandModeCases, AMemberOfATypedefStructureKeepsItsValueWhileOff) {
  EXPECT_EQ(RunSrc(InModule("class C;\n"
                            "  typedef struct { rand bit [3:0] a, b; } p_t;\n"
                            "  rand p_t s;\n"
                            "  constraint k { s.b != 9; }\n"
                            "endclass\n",
                            "    static C c = new;\n"
                            "    static int held = 0;\n"
                            "    c.s.a = 5;\n"
                            "    c.s.b = 9;\n"
                            "    c.s.a.rand_mode(0);\n"
                            "    repeat (16) begin\n"
                            "      void'(c.randomize());\n"
                            "      if (c.s.a == 5 && c.s.b != 9) held++;\n"
                            "    end\n"
                            "    $display(\"%0d %0d %0d\", held, "
                            "c.s.a.rand_mode(), c.s.b.rand_mode());\n")),
            "16 0 1\n");
}

std::string ThroughAMethod(const std::string& off) {
  return InModule(
      "class C;\n"
      "  rand bit [3:0] x;\n"
      "  function void stop();\n"
      "    " +
          off +
          "\n"
          "  endfunction\n"
          "endclass\n",
      "    static C c = new;\n"
      "    static int held = 0;\n"
      "    c.x = 6;\n"
      "    c.stop();\n"
      "    repeat (16) begin\n"
      "      void'(c.randomize());\n"
      "      if (c.x == 6) held++;\n"
      "    end\n"
      "    $display(\"%0d %0d\", held, c.x.rand_mode());\n");
}

TEST(RandModeCases, AnExplicitThisInAMethodTakesEffect) {
  EXPECT_EQ(RunSrc(ThroughAMethod("this.x.rand_mode(0);")), "16 0\n");
}

TEST(RandModeCases, DISABLED_AnImplicitThisVariableInAMethodTakesEffect) {
  EXPECT_EQ(RunSrc(ThroughAMethod("x.rand_mode(0);")), "16 0\n");
}

TEST(RandModeCases, DISABLED_AnUnprefixedObjectCallInAMethodTakesEffect) {
  EXPECT_EQ(RunSrc(ThroughAMethod("rand_mode(0);")), "16 0\n");
}

TEST(RandModeCases, AStaticVariablesModeIsSharedAcrossTheHierarchy) {
  EXPECT_EQ(
      RunSrc(InModule("class B;\n"
                      "  static rand bit [3:0] s;\n"
                      "endclass\n"
                      "class D extends B;\n"
                      "endclass\n",
                      "    static B b = new;\n"
                      "    static D d = new;\n"
                      "    static int held = 0;\n"
                      "    B::s = 7;\n"
                      "    d.s.rand_mode(0);\n"
                      "    repeat (16) begin\n"
                      "      void'(b.randomize());\n"
                      "      if (B::s == 7) held++;\n"
                      "    end\n"
                      "    $display(\"%0d %0d\", held, b.s.rand_mode());\n")),
      "16 0\n");
}

TEST(RandModeCases, ARealSwitchedOffKeepsItsValueAndDecidesACondition) {
  for (const char* type : {"real", "shortreal", "realtime"}) {
    EXPECT_EQ(RunSrc(InModule(
                  "class C;\n"
                  "  rand " +
                      std::string(type) +
                      " r;\n"
                      "  rand int x;\n"
                      "  constraint c { if (r > 2.0) x == 5; else x == 6; }\n"
                      "endclass\n",
                  "    static C o = new;\n"
                  "    o.r = 2.5;\n"
                  "    o.r.rand_mode(0);\n"
                  "    void'(o.randomize());\n"
                  "    $display(\"%0.1f %0d\", o.r, o.x);\n")),
              "2.5 5\n")
        << type;
  }
}

TEST(RandModeCases, ARealElementSwitchedOffKeepsItsValue) {
  EXPECT_EQ(RunSrc(InModule("class C;\n"
                            "  rand real a[2];\n"
                            "endclass\n",
                            "    static C o = new;\n"
                            "    o.a[1] = 2.5;\n"
                            "    o.a[1].rand_mode(0);\n"
                            "    void'(o.randomize());\n"
                            "    $display(\"%0.1f\", o.a[1]);\n")),
            "2.5\n");
}

TEST(RandModeCases, ARealOfAContainedObjectKeepsItsValueWhileOff) {
  EXPECT_EQ(RunSrc(InModule("class In;\n"
                            "  rand real r;\n"
                            "endclass\n"
                            "class Out;\n"
                            "  rand In i = new;\n"
                            "endclass\n",
                            "    static Out o = new;\n"
                            "    o.i.r = 2.5;\n"
                            "    o.i.r.rand_mode(0);\n"
                            "    void'(o.randomize());\n"
                            "    $display(\"%0.1f\", o.i.r);\n")),
            "2.5\n");
}

TEST(RandModeCases, ARealLeftOutOfTheArgumentListKeepsItsValue) {
  EXPECT_EQ(RunSrc(InModule("class C;\n"
                            "  rand real r;\n"
                            "  rand int x;\n"
                            "endclass\n",
                            "    static C o = new;\n"
                            "    o.r = 2.5;\n"
                            "    void'(o.randomize(x));\n"
                            "    $display(\"%0.1f\", o.r);\n")),
            "2.5\n");
}

std::string HeldAtNine(const std::string& constraint,
                       const std::string& check) {
  return RunSrc(
      InModule("class C;\n"
               "  rand bit [7:0] x, y;\n"
               "  constraint c { " +
                   constraint +
                   " }\n"
                   "endclass\n",
               "    static C o = new;\n"
               "    static int held = 0;\n"
               "    o.x = 9;\n"
               "    o.x.rand_mode(0);\n"
               "    repeat (16) if (" +
                   check +
                   ") held++;\n"
                   "    $display(\"%0d\", held);\n"));
}

TEST(RandModeCases, AFalseRelationOfAVariableSwitchedOffFailsTheCall) {
  EXPECT_EQ(HeldAtNine("x % 20 == 19;", "o.randomize() == 0 && o.x == 9"),
            "16\n");
}

TEST(RandModeCases, ASoftBoundLeavesAVariableSwitchedOffAlone) {
  EXPECT_EQ(HeldAtNine("soft x < 3; y == 4;",
                       "o.randomize() && o.x == 9 && o.y == 4"),
            "16\n");
}

TEST(RandModeCases, ASoftDistributionLeavesAVariableSwitchedOffAlone) {
  EXPECT_EQ(HeldAtNine("soft x dist {3 := 1}; y == 4;",
                       "(o.randomize() || 1) && o.x == 9"),
            "16\n");
}

TEST(RandModeCases, AThisQualifiedVariableSwitchedOffIsRead) {
  EXPECT_EQ(RunSrc(InModule("class C;\n"
                            "  rand bit [7:0] x, y;\n"
                            "  constraint k { y == this.x; }\n"
                            "endclass\n",
                            "    static C o = new;\n"
                            "    static int ok;\n"
                            "    o.x = 7;\n"
                            "    o.x.rand_mode(0);\n"
                            "    ok = o.randomize();\n"
                            "    $display(\"%0d %0d\", ok, o.y);\n")),
            "1 7\n");
}

TEST(RandModeCases, AVariableHidingAStaticOneHasAModeOfItsOwn) {
  EXPECT_EQ(RunSrc(InModule("class B;\n"
                            "  static rand bit [3:0] s;\n"
                            "endclass\n"
                            "class D extends B;\n"
                            "  rand bit [3:0] s;\n"
                            "endclass\n",
                            "    static B b = new;\n"
                            "    static D d = new;\n"
                            "    d.s.rand_mode(0);\n"
                            "    $display(\"%0d %0d\", d.s.rand_mode(), "
                            "b.s.rand_mode());\n")),
            "0 1\n");
}

TEST(RandModeCases, AStaticHandleOfAPackagesClassIsTheObject) {
  EXPECT_EQ(RunSrc("package p;\n"
                   "  class C;\n"
                   "    static C h;\n"
                   "    rand bit [3:0] v;\n"
                   "  endclass\n"
                   "endpackage\n"
                   "module t;\n"
                   "  initial begin\n"
                   "    p::C::h = new;\n"
                   "    $display(\"%0d\", p::C::h.v.rand_mode());\n"
                   "    p::C::h.rand_mode(0);\n"
                   "    $display(\"%0d\", p::C::h.v.rand_mode());\n"
                   "    p::C::h.v.rand_mode(1);\n"
                   "    $display(\"%0d\", p::C::h.v.rand_mode());\n"
                   "  end\n"
                   "endmodule\n"),
            "1\n0\n1\n");
}

TEST(RandModeCases, TheObjectCallPassesOverAMemberThatIsNotRandom) {
  EXPECT_EQ(RunSrc(InModule("class C;\n"
                            "  int p;\n"
                            "  rand bit [3:0] x;\n"
                            "  randc bit [3:0] k;\n"
                            "  function C me(); return this; endfunction\n"
                            "endclass\n",
                            "    static C c = new;\n"
                            "    c.rand_mode(0);\n"
                            "    $display(\"%0d %0d\", c.x.rand_mode(), "
                            "c.k.rand_mode());\n"
                            "    c.me().k.rand_mode(1);\n"
                            "    $display(\"%0d %0d\", c.x.rand_mode(), "
                            "c.k.rand_mode());\n")),
            "0 0\n0 1\n");
}

TEST(RandModeCases, SuperAndABaseScopeSetTheModesOfTheRunningObject) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class B;\n"
          "  rand bit [3:0] x, y, a[2];\n"
          "endclass\n"
          "class D extends B;\n"
          "  rand bit [3:0] z;\n"
          "  function void all_off(); super.rand_mode(0); endfunction\n"
          "  function void all_on(); B::rand_mode(1); endfunction\n"
          "  function void x_off(); super.x.rand_mode(0); endfunction\n"
          "  function void element_off(); super.a[1].rand_mode(0); "
          "endfunction\n"
          "  function int x_mode(); return super.x.rand_mode(); endfunction\n"
          "endclass\n"
          "module t;\n"
          "  D d = new, other = new;\n"
          "  initial begin\n"
          "    d.all_off();\n"
          "    $display(\"%0d %0d %0d\", d.x.rand_mode(), d.y.rand_mode(), "
          "d.z.rand_mode());\n"
          "    d.all_on();\n"
          "    $display(\"%0d %0d %0d\", d.x.rand_mode(), d.y.rand_mode(), "
          "d.z.rand_mode());\n"
          "    d.x_off();\n"
          "    d.element_off();\n"
          "    $display(\"%0d %0d %0d\", d.x.rand_mode(), d.y.rand_mode(), "
          "d.x_mode());\n"
          "    $display(\"%0d %0d\", d.a[0].rand_mode(), d.a[1].rand_mode());\n"
          "    $display(\"%0d %0d\", other.x.rand_mode(), other.x_mode());\n"
          "  end\n"
          "endmodule\n",
          f),
      "0 0 0\n1 1 1\n0 1 0\n1 0\n1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(RandModeCases, ACallThroughANullVariableIsReported) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C;\n"
      "  rand bit [3:0] x;\n"
      "endclass\n"
      "module t;\n"
      "  C o;\n"
      "  initial o.rand_mode(0);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "method 'rand_mode' called through the null handle 'o'", 6, "8.4"));
}

TEST(RandModeCases, AnotherVariablesModeStaysWhenOneIsSet) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module m;\n"
          "  class C;\n"
          "    rand bit [3:0] a[2];\n"
          "    rand struct { rand bit [3:0] f; } s;\n"
          "    rand bit [3:0] z, zoom;\n"
          "  endclass\n"
          "  C o = new;\n"
          "  int kept;\n"
          "  initial begin\n"
          "    o.a[0] = 5;\n"
          "    o.s.f = 6;\n"
          "    o.zoom = 7;\n"
          "    o.a[0].rand_mode(0);\n"
          "    o.s.f.rand_mode(0);\n"
          "    o.zoom.rand_mode(0);\n"
          "    o.z.rand_mode(0);\n"
          "    $display(\"%0d %0d %0d %0d %0d\", o.a[0].rand_mode(),\n"
          "             o.a[1].rand_mode(), o.s.f.rand_mode(),\n"
          "             o.zoom.rand_mode(), o.z.rand_mode());\n"
          "    o.z.rand_mode(1);\n"
          "    $display(\"%0d %0d %0d %0d %0d\", o.a[0].rand_mode(),\n"
          "             o.a[1].rand_mode(), o.s.f.rand_mode(),\n"
          "             o.zoom.rand_mode(), o.z.rand_mode());\n"
          "    kept = 1;\n"
          "    repeat (8) begin\n"
          "      void'(o.randomize());\n"
          "      if (o.a[0] != 5 || o.s.f != 6 || o.zoom != 7) kept = 0;\n"
          "    end\n"
          "    $display(\"%0d\", kept);\n"
          "  end\n"
          "endmodule\n",
          f),
      "0 1 0 0 0\n0 1 0 0 1\n1\n");
}

}  // namespace
