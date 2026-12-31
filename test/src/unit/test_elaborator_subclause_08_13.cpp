#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <string>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(InheritanceElaboration, ClassExtendsOk) {
  EXPECT_TRUE(
      ElabOk("class Base;\n"
             "  int x;\n"
             "endclass\n"
             "class Derived extends Base;\n"
             "  int y;\n"
             "endclass\n"
             "module m;\n"
             "  Derived d;\n"
             "endmodule\n"));
}

TEST(InheritanceElaboration, ExtendFinalClassError) {
  ElabFixture f;
  ElaborateSrc(
      "class :final TopPacket;\n"
      "endclass\n"
      "class BrokenPacket extends TopPacket;\n"
      "endclass\n"
      "module m;\n"
      "  BrokenPacket b;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot extend a class declared ':final'", 3,
                            "8.13"));
}

TEST(InheritanceElaboration, FinalClassAloneOk) {
  EXPECT_TRUE(
      ElabOk("class :final Sealed;\n"
             "  int x;\n"
             "endclass\n"
             "module m;\n"
             "  Sealed s;\n"
             "endmodule\n"));
}

TEST(InheritanceElaboration, MultiLevelInheritanceOk) {
  EXPECT_TRUE(
      ElabOk("class A;\n"
             "endclass\n"
             "class B extends A;\n"
             "endclass\n"
             "class C extends B;\n"
             "endclass\n"
             "module m;\n"
             "  C c;\n"
             "endmodule\n"));
}

TEST(InheritanceElaboration, ExtendFinalInChainError) {
  ElabFixture f;
  ElaborateSrc(
      "class A;\n"
      "endclass\n"
      "class :final B extends A;\n"
      "endclass\n"
      "class C extends B;\n"
      "endclass\n"
      "module m;\n"
      "  C c;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot extend a class declared ':final'", 5,
                            "8.13"));
}

TEST(InheritanceElaboration, SubclassWithAdditionalMembersOk) {
  EXPECT_TRUE(
      ElabOk("class Packet;\n"
             "  int data;\n"
             "endclass\n"
             "class LinkedPacket extends Packet;\n"
             "  LinkedPacket next;\n"
             "  function LinkedPacket get_next();\n"
             "    get_next = next;\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "  LinkedPacket lp;\n"
             "endmodule\n"));
}

TEST(InheritanceElaboration, FinalDerivedClassOk) {
  EXPECT_TRUE(
      ElabOk("class Base;\n"
             "  int x;\n"
             "endclass\n"
             "class :final Leaf extends Base;\n"
             "  int y;\n"
             "endclass\n"
             "module m;\n"
             "  Leaf l;\n"
             "endmodule\n"));
}

TEST(InheritanceElaboration, ClassExtendingItselfError) {
  ElabFixture f;
  ElaborateSrc(
      "class A extends A;\n"
      "endclass\n"
      "module t;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class 'A' inherits from itself", 1, "8.13"));
}

TEST(InheritanceElaboration, MutualExtensionCycleReportedOnce) {
  ElabFixture f;
  ElaborateSrc(
      "class A extends B;\n"
      "endclass\n"
      "class B extends A;\n"
      "endclass\n"
      "module t;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class 'A' inherits from itself", 1, "8.13"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "class 'B' inherits from itself", 3, "8.13"));
}

TEST(InheritanceElaboration, CycleReachedFromOutsideReportsItsOwnClass) {
  ElabFixture f;
  ElaborateSrc(
      "class C extends A;\n"
      "endclass\n"
      "module t;\n"
      "  class A extends B;\n"
      "  endclass\n"
      "  class B extends A;\n"
      "  endclass\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class 'A' inherits from itself", 4, "8.13"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "class 'C' inherits from itself", 1, "8.13"));
}

TEST(InheritanceElaboration, ASuperParameterOnACycleOfBasesIsLookedUpOnce) {
  ElabFixture f;
  ElaborateSrc(
      "class A extends B;\n"
      "endclass\n"
      "class B extends A;\n"
      "  localparam int Q = super.P;\n"
      "endclass\n"
      "module t;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class 'A' inherits from itself", 1, "8.13"));
}

struct LoopOfBases {
  std::string classes;
  std::vector<std::string> undeclared;
};

TEST(InheritanceElaboration, ABaseSoughtInTheClassItIsTheBaseOfIsReported) {
  const std::vector<LoopOfBases> kLoops = {
      {"class A extends A::T; endclass\n", {"A"}},
      {("class A extends B::T; endclass\n"
        "class B extends A::T; endclass\n"),
       {"A", "B"}},
      {("class A extends B::T; endclass\n"
        "class B extends C::T; endclass\n"
        "class C extends A::T; endclass\n"),
       {"A", "B", "C"}},
      {("class A extends B::T; endclass\n"
        "class B extends B::T; endclass\n"),
       {"A", "B"}},
  };
  for (const LoopOfBases& loop : kLoops) {
    ElabFixture f;
    ElaborateSrc(loop.classes + "module m; A a; endmodule\n", f);
    EXPECT_EQ(f.diag.ErrorCount(), loop.undeclared.size()) << loop.classes;
    for (std::size_t i = 0; i < loop.undeclared.size(); ++i) {
      EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                                "class '" + loop.undeclared[i] +
                                    "' extends 'T', which nothing declares",
                                static_cast<uint32_t>(i + 1), "8.13"))
          << loop.classes;
    }
  }
}

TEST(InheritanceElaboration, ATypeSoughtAlongALoopOfBasesEndsTheSearch) {
  ElabFixture f;
  ElaborateSrc(
      "typedef class B;\n"
      "class A extends B; endclass\n"
      "class B extends A; endclass\n"
      "typedef A::nosuch t;\n"
      "module m; endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class 'A' inherits from itself", 2, "8.13"));
}

TEST(InheritanceElaboration, ABaseInheritedByTheClassItIsNamedThroughIsFound) {
  EXPECT_TRUE(
      ElabOk("class C; class T; int x; endclass endclass\n"
             "class B extends C; endclass\n"
             "class A extends B::T; endclass\n"
             "module m;\n"
             "  A a = new;\n"
             "  initial a.x = 1;\n"
             "endmodule\n"));
}

TEST(InheritanceElaboration, NestedClassExtendingItselfError) {
  ElabFixture f;
  ElaborateSrc(
      "class Outer;\n"
      "  class In extends In;\n"
      "  endclass\n"
      "endclass\n"
      "module t;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class 'In' inherits from itself", 2, "8.13"));
}

TEST(InheritanceElaboration, ExtendFinalClassFromAnyScopeIsAnError) {
  ElabFixture f;
  ElaborateSrc(
      "class :final F; endclass\n"
      "package p;\n"
      "  class P extends F; endclass\n"
      "endpackage\n"
      "module m;\n"
      "  class :final G; endclass\n"
      "  class M extends G; endclass\n"
      "  class O;\n"
      "    class N extends F; endclass\n"
      "  endclass\n"
      "endmodule\n",
      f);
  for (const int kLine : {3, 7, 9}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "cannot extend a class declared ':final'", kLine,
                              "8.13"))
        << kLine;
  }
}

TEST(InheritanceElaboration, ABaseIsTheClassItsOwnScopeResolves) {
  ElabFixture f;
  ElaborateSrc(
      "class :final J; endclass\n"
      "module a;\n"
      "  class :final K; endclass\n"
      "endmodule\n"
      "module b;\n"
      "  class K; endclass\n"
      "  class D extends K; endclass\n"
      "  class J; endclass\n"
      "  class DJ extends J; endclass\n"
      "endmodule\n"
      "module c;\n"
      "  class :final K; endclass\n"
      "  class E extends K; endclass\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  const char* const kMessage = "cannot extend a class declared ':final'";
  EXPECT_TRUE(ReportedError(diags, kMessage, 13, "8.13"));
  EXPECT_FALSE(ReportedError(diags, kMessage, 7, "8.13"));
  EXPECT_FALSE(ReportedError(diags, kMessage, 9, "8.13"));
}

TEST(InheritanceElaboration, ExtendFinalClassInEveryOtherPlaceIsAnError) {
  ElabFixture f;
  ElaborateSrc(
      "class :final F; endclass\n"
      "class :final FP #(int N = 1); endclass\n"
      "class Open; endclass\n"
      "package pk;\n"
      "  class :final G; endclass\n"
      "endpackage\n"
      "class B1 extends Open; endclass\n"
      "class B2 extends pk::G; endclass\n"
      "class B3 extends FP #(3); endclass\n"
      "program pr;\n"
      "  class B4 extends F; endclass\n"
      "  class B5 extends Open; endclass\n"
      "endprogram\n"
      "interface itf;\n"
      "  class B6 extends F; endclass\n"
      "  class B7 extends Open; endclass\n"
      "endinterface\n"
      "module m;\n"
      "  if (1) begin : g\n"
      "    class B8 extends F; endclass\n"
      "    class B9 extends Open; endclass\n"
      "  end\n"
      "  F f;\n"
      "  FP #(2) fp;\n"
      "  initial begin f = new; fp = new; end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  for (const int kLine : {8, 9, 11, 15, 20}) {
    EXPECT_TRUE(ReportedError(diags, "cannot extend a class declared ':final'",
                              kLine, "8.13"))
        << kLine;
  }
  for (const int kLine : {7, 12, 16, 21, 25}) {
    EXPECT_FALSE(ErrorOnLine(diags, kLine)) << kLine;
  }
}

TEST(InheritanceElaboration,
     DISABLED_ExtendFinalClassThroughATypedefOrANestedSiblingIsAnError) {
  ElabFixture f;
  ElaborateSrc(
      "class :final F; endclass\n"
      "typedef F FT;\n"
      "package pk;\n"
      "  class :final G; endclass\n"
      "  typedef G GT;\n"
      "endpackage\n"
      "class B1 extends FT; endclass\n"
      "class B2 extends pk::GT; endclass\n"
      "class Out;\n"
      "  class :final NF; endclass\n"
      "  class B3 extends NF; endclass\n"
      "endclass\n"
      "module m;\n"
      "  typedef F MT;\n"
      "  class B4 extends MT; endclass\n"
      "  class B5 extends Out; endclass\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  for (const int kLine : {7, 8, 11, 15}) {
    EXPECT_TRUE(ReportedError(diags, "cannot extend a class declared ':final'",
                              kLine, "8.13"))
        << kLine;
  }
  EXPECT_FALSE(ErrorOnLine(diags, 16));
}

TEST(InheritanceElaboration,
     DISABLED_ALocalparamNamingAnInheritedParameterIsConstant) {
  ElabFixture f;
  ElaborateSrc(
      "class D;\n"
      "  parameter int N = 5;\n"
      "  localparam int M = 7;\n"
      "  parameter logic [1:0][3:0] DQ = 8'h6c;\n"
      "  typedef struct packed { logic [3:0] a; logic [3:0] b; } st;\n"
      "  parameter st SP = '{4'h3, 4'h9};\n"
      "endclass\n"
      "class E extends D;\n"
      "  localparam V1 = N + 1;\n"
      "  localparam V2 = M;\n"
      "  localparam V3 = DQ[1];\n"
      "  localparam V4 = SP.b;\n"
      "endclass\n"
      "class F #(int P = 3) extends D;\n"
      "endclass\n"
      "class G extends F #(4);\n"
      "  localparam V5 = P * 2;\n"
      "endclass\n"
      "class H extends G;\n"
      "  localparam V6 = N + P + M;\n"
      "endclass\n"
      "interface class IA;\n"
      "  parameter int IN = 5;\n"
      "endclass\n"
      "interface class IB extends IA;\n"
      "  localparam V7 = IN + 1;\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  for (const int kLine : {9, 10, 11, 12, 17, 20, 26}) {
    EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), kLine)) << kLine;
  }
}

TEST(InheritanceElaboration, ABaseIsLookedForWhereItsSubclassStands) {
  EXPECT_TRUE(
      ElabOk("class B; endclass\n"
             "class A extends B; endclass\n"
             "module m;\n"
             "  class B extends A;\n"
             "    int x;\n"
             "  endclass\n"
             "  B b = new;\n"
             "  initial b.x = 1;\n"
             "endmodule\n"));
  EXPECT_TRUE(
      ElabOk("package p;\n"
             "  class B; endclass\n"
             "  class A extends B; endclass\n"
             "endpackage\n"
             "module m;\n"
             "  import p::A;\n"
             "  class B extends A;\n"
             "    int x;\n"
             "  endclass\n"
             "  B b = new;\n"
             "  initial b.x = 1;\n"
             "endmodule\n"));
}

TEST(InheritanceElaboration, AnInnerClassTakesTheBaseOfTheModuleAroundIt) {
  for (const char* inner :
       {"class Out; class D extends B; endclass endclass\n"
        "  Out::D d = new;\n"
        "  initial d.x = 1;\n",
        "class Out; class Mid; class D extends B; endclass endclass endclass\n"
        "  Out::Mid::D d = new;\n"
        "  initial d.x = 1;\n",
        "if (1) begin : g\n"
        "    class D extends B; endclass\n"
        "    D d = new;\n"
        "    initial d.x = 1;\n"
        "  end\n",
        "if (0) begin : h\n"
        "  end else begin : g\n"
        "    class D extends B; endclass\n"
        "    D d = new;\n"
        "    initial d.x = 1;\n"
        "  end\n",
        "case (1)\n"
        "    1: begin : g\n"
        "      class D extends B; endclass\n"
        "      D d = new;\n"
        "      initial d.x = 1;\n"
        "    end\n"
        "  endcase\n"}) {
    SCOPED_TRACE(inner);
    EXPECT_TRUE(ElabOk(std::string("class B; endclass\n"
                                   "module m;\n"
                                   "  class B; int x; endclass\n"
                                   "  ")
                           .append(inner)
                           .append("endmodule\n")));
  }
}

TEST(InheritanceElaboration, AnInnerClassOfAPackageTakesThePackagesBase) {
  EXPECT_TRUE(
      ElabOk("class B; endclass\n"
             "package p;\n"
             "  class B; int x; endclass\n"
             "  class Out; class D extends B; endclass endclass\n"
             "  function automatic void f();\n"
             "    Out::D d = new;\n"
             "    d.x = 1;\n"
             "  endfunction\n"
             "endpackage\n"
             "module m; endmodule\n"));
}

}  // namespace
