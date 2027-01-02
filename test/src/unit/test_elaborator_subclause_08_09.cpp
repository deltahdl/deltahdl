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

TEST(StaticPropertyBehindAnInputPort, AHandleInAStructureLeadsToIt) {
  ElabFixture f;
  ElaborateSrc(R"(class C;
  static logic x;
endclass
module t(input .p(s.h));
  struct { C h; logic f; } s;
  initial s.h.x = 1;
endmodule
)",
               f);
  EXPECT_FALSE(f.has_errors);
}

TEST(StaticPropertyBehindAnInputPort, AHandleLeadsToIt) {
  ElabFixture f;
  ElaborateSrc(R"(class C;
  static logic s;
endclass
module t(input var C h);
  assign h.s = 1;
endmodule
)",
               f);
  EXPECT_FALSE(f.has_errors);
}

TEST(StaticPropertyBehindAnInputPort, ABlocksClassHasOneOfItsOwn) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  class C;
    static logic s;
  endclass
  C h;
  if (1) begin : g
    class C;
      static logic s;
    endclass
    C k;
    assign k.s = 0;
  end
  assign h.s = 1;
endmodule
)",
               f);
  EXPECT_FALSE(f.has_errors);
}

TEST(StaticPropertyBehindAnInputPort,
     ABaseBehindUnknownArgumentsIsNotFollowed) {
  ElabFixture f;
  ElaborateSrc(R"(module low;
  int v;
  class B;
    static logic s;
  endclass
  class D #(int N = 1) extends B; endclass
  class E extends D #(v); endclass
  E h;
endmodule
module t;
  low m();
  assign m.h.s = 1;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class 'D' parameter override is not a constant exp"
                            "ression",
                            7, "23.10.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(StaticPropertyBehindAnInputPort,
     ABaseFurtherBehindUnknownArgumentsIsNotFollowed) {
  ElabFixture f;
  ElaborateSrc(R"(module low;
  int v;
  class B;
    static logic s;
  endclass
  class M extends B; endclass
  class D #(int N = 1) extends M; endclass
  class E extends D #(v); endclass
  E h;
endmodule
module t;
  low m();
  assign m.h.s = 1;
endmodule
)",
               f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "class 'D' parameter override is not a constant expression",
                    8, "23.10.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
