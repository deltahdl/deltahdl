#include <gtest/gtest.h>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(StaticClassPropertyElaboration, BasicStaticPropertyOk) {
  EXPECT_TRUE(
      ElabOk("class Packet;\n"
             "  static integer fileID;\n"
             "endclass\n"
             "module m;\n"
             "  Packet p;\n"
             "endmodule\n"));
}

TEST(StaticClassPropertyElaboration, StaticPropertyWithInitializerOk) {
  EXPECT_TRUE(
      ElabOk("class Packet;\n"
             "  static int count = 0;\n"
             "endclass\n"
             "module m;\n"
             "  Packet p;\n"
             "endmodule\n"));
}

TEST(StaticClassPropertyElaboration, MixedStaticAndInstanceOk) {
  EXPECT_TRUE(
      ElabOk("class C;\n"
             "  static int shared_val;\n"
             "  int inst_val;\n"
             "endclass\n"
             "module m;\n"
             "  C c;\n"
             "endmodule\n"));
}

TEST(StaticClassPropertyElaboration, AccessViaInstanceOk) {
  EXPECT_TRUE(
      ElabOk("class Packet;\n"
             "  static int fileID;\n"
             "endclass\n"
             "module m;\n"
             "  Packet p;\n"
             "  initial begin\n"
             "    p = new;\n"
             "    p.fileID = 1;\n"
             "  end\n"
             "endmodule\n"));
}

TEST(StaticClassPropertyElaboration, AccessViaScopeOk) {
  EXPECT_TRUE(
      ElabOk("class Packet;\n"
             "  static int fileID;\n"
             "endclass\n"
             "module m;\n"
             "  int x;\n"
             "  initial begin\n"
             "    x = Packet::fileID;\n"
             "  end\n"
             "endmodule\n"));
}

TEST(StaticClassPropertyElaboration, MultipleStaticDeclaratorsOk) {
  EXPECT_TRUE(
      ElabOk("class C;\n"
             "  static int a, b;\n"
             "endclass\n"
             "module m;\n"
             "  C c;\n"
             "endmodule\n"));
}

TEST(WritersOfAStaticProperty, TwoThroughTwoHandlesAreReported) {
  ElabFixture f;
  ElaborateSrc(R"(module top;
  class C;
    static bit s;
  endclass
  C g, h;
  assign g.s = 1'b1;
  assign h.s = 1'b0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 'h.s'", 7,
      "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(WritersOfAStaticProperty, OneThroughTheClassIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module top;
  class C;
    static bit s;
  endclass
  C h;
  assign h.s = 1'b1;
  initial C::s = 1'b0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "element 'h.s' has both a continuous assignment "
                            "and a procedural assignment",
                            6, "10.3.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(WritersOfAStaticProperty, OneThroughADerivedClassIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module top;
  class B;
    static bit s;
  endclass
  class D extends B;
  endclass
  B b;
  D d;
  assign b.s = 1'b1;
  always_comb d.s = 1'b0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "variable 'd.s' driven by always_comb and continuous assignment", 10,
      "10.3.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(WritersOfAStaticProperty, ItsInitializerIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module top;
  class C;
    static bit s = 1'b0;
  endclass
  C h;
  assign h.s = 1'b1;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "variable 'h.s' has both an initializer and a continuous assignment", 6,
      "10.3.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(WritersOfAStaticProperty, OneBehindAStaticHandleIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module top;
  class N;
    static bit s;
  endclass
  class C;
    static N n = new;
  endclass
  C h = new;
  N g = new;
  assign h.n.s = 1'b1;
  assign g.s = 1'b0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 'g.s'", 11,
      "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(WritersOfAStaticProperty, OneInAnotherModuleIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(package p;
  class C;
    static bit s;
  endclass
endpackage
module low;
  p::C h;
  logic a = 1;
  always_comb h.s = a;
endmodule
module top;
  import p::*;
  low u();
  initial C::s = 1'b0;
endmodule
)",
               f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "variable 'h.s' driven by always_comb and another process",
                    9, "9.2.2.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
