#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "elaborator/elaborator.h"
#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "helpers_rtlir_lookup.h"
#include "helpers_separate_units.h"
#include "parser/ast_specify.h"

using namespace delta;

namespace {

RtlirDesign* ElaborateUnits(const std::vector<std::string>& srcs,
                            ElabFixture& f, std::string_view top = "") {
  Elaborator elab(f.arena, f.diag,
                  ParseUnitsApart(srcs, f.mgr, f.arena, f.diag));
  auto* design = elab.Elaborate(top);
  f.has_errors = f.diag.HasErrors();
  return design;
}

TEST(SeparateCompilationUnits, ABodyInAUnitBeforeItsClassIsReported) {
  ElabFixture method;
  ElaborateUnits({"function int C::f();\n"
                  "  return 1;\n"
                  "endfunction\n"
                  "module top;\n"
                  "endmodule\n",
                  "class C;\n"
                  "  extern function int f();\n"
                  "endclass\n"},
                 method, "top");
  EXPECT_TRUE(ReportedError(method.diag.Diagnostics(),
                            "comes before the declaration of class", 1,
                            "8.24"));
  ElabFixture constraint;
  ElaborateUnits({"constraint C::p { x > 0; }\n"
                  "module top;\n"
                  "endmodule\n",
                  "class C;\n"
                  "  rand int x;\n"
                  "  constraint p;\n"
                  "endclass\n"},
                 constraint, "top");
  EXPECT_TRUE(ReportedError(constraint.diag.Diagnostics(),
                            "external constraint block 'C::p' comes before the "
                            "declaration of class 'C' ends",
                            1, "18.5.1"));
}

TEST(SeparateCompilationUnits, EachUnitsTypedefIsItsOwn) {
  ElabFixture f;
  auto* design = ElaborateUnits({"typedef logic [3:0] word_t;\n"
                                 "module top;\n"
                                 "  word_t a;\n"
                                 "  child c();\n"
                                 "endmodule\n",
                                 "typedef logic [7:0] word_t;\n"
                                 "module child;\n"
                                 "  word_t b;\n"
                                 "endmodule\n"},
                                f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto* a = FindVar(design, "top", "a");
  const auto* b = FindVar(design, "child", "b");
  ASSERT_NE(a, nullptr);
  ASSERT_NE(b, nullptr);
  EXPECT_EQ(a->width, 4u);
  EXPECT_EQ(b->width, 8u);
}

TEST(SeparateCompilationUnits, OneNameInTwoUnitsIsNoRedeclaration) {
  ElabFixture f;
  auto* design = ElaborateUnits({"int g;\n"
                                 "module top;\n"
                                 "  int x;\n"
                                 "  initial x = g;\n"
                                 "  child c();\n"
                                 "endmodule\n",
                                 "int g;\n"
                                 "module child;\n"
                                 "  int y;\n"
                                 "  initial y = g;\n"
                                 "endmodule\n"},
                                f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(SeparateCompilationUnits, AnotherUnitsVariableIsUnresolved) {
  ElabFixture f;
  ElaborateUnits({"int shared;\n"
                  "module a; endmodule\n",
                  "module top;\n"
                  "  int y;\n"
                  "  initial y = shared;\n"
                  "endmodule\n"},
                 f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "'shared'", 3, "23.9"));
}

TEST(SeparateCompilationUnits, AnotherUnitsNameUnderDollarUnitIsUndeclared) {
  ElabFixture f;
  ElaborateUnits({"int g;\n"
                  "module a; endmodule\n",
                  "module top;\n"
                  "  int y;\n"
                  "  initial y = $unit::g;\n"
                  "endmodule\n"},
                 f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "undeclared identifier '$unit::g'", 3, "3.12.1"));
}

TEST(SeparateCompilationUnits, ModulesOfEveryUnitBindAndRootTheDesign) {
  ElabFixture f;
  auto* design = ElaborateUnits({"module top;\n"
                                 "  child c();\n"
                                 "endmodule\n",
                                 "module child;\n"
                                 "  logic [2:0] z;\n"
                                 "endmodule\n"},
                                f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ASSERT_EQ(design->top_modules.size(), 1u);
  EXPECT_EQ(design->top_modules[0]->name, "top");
  EXPECT_NE(FindVar(design, "child", "z"), nullptr);
}

TEST(SeparateCompilationUnits, PackageOfOneUnitImportedInAnother) {
  ElabFixture f;
  auto* design = ElaborateUnits({"package p;\n"
                                 "  typedef logic [5:0] t;\n"
                                 "endpackage\n",
                                 "module top;\n"
                                 "  import p::*;\n"
                                 "  t v;\n"
                                 "endmodule\n"},
                                f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto* v = FindVar(design, "top", "v");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->width, 6u);
}

TEST(SeparateCompilationUnits, ModuleOfTheSameUnitKeepsItsScope) {
  ElabFixture f;
  auto* design = ElaborateUnits({"typedef logic [4:0] w_t;\n"
                                 "module top;\n"
                                 "  mid m();\n"
                                 "endmodule\n"
                                 "module mid;\n"
                                 "  w_t x;\n"
                                 "endmodule\n",
                                 "typedef logic [1:0] w_t;\n"
                                 "module other; endmodule\n"},
                                f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto* x = FindVar(design, "mid", "x");
  ASSERT_NE(x, nullptr);
  EXPECT_EQ(x->width, 5u);
}

TEST(SeparateCompilationUnits, UnitFunctionReadingAnotherUnitsVariable) {
  ElabFixture f;
  ElaborateUnits({"int only_a;\n"
                  "module a; endmodule\n",
                  "function int f();\n"
                  "  return only_a;\n"
                  "endfunction\n"
                  "module top; endmodule\n"},
                 f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "'only_a'", 2, "23.9"));
}

TEST(SeparateCompilationUnits, EachElementTakesItsOwnUnitsTimeScale) {
  ElabFixture f;
  ElaborateUnits({"module a; endmodule\n",
                  "timeunit 1ns;\n"
                  "timeprecision 1ps;\n"
                  "module b; endmodule\n"},
                 f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "some design elements specify time unit and "
                            "precision while others do not",
                            1, "3.14.2.3"));
}

TEST(SeparateCompilationUnits, AnonymousProgramSharesOnlyItsOwnUnitsNames) {
  ElabFixture f;
  ElaborateUnits({"program;\n"
                  "  function int f(); return 0; endfunction\n"
                  "endprogram\n"
                  "module a; endmodule\n",
                  "function int f(); return 1; endfunction\n"
                  "module b; endmodule\n"},
                 f);
  for (const auto& d : f.diag.Diagnostics()) EXPECT_NE(d.subclause, "24.6");
}

TEST(SeparateCompilationUnits, PackageItemOfOneUnitReachedByScopeResolution) {
  ElabFixture f;
  auto* design = ElaborateUnits({"package p;\n"
                                 "  parameter int K = 3;\n"
                                 "endpackage\n",
                                 "module top;\n"
                                 "  localparam int R = p::K;\n"
                                 "  logic [R-1:0] v;\n"
                                 "endmodule\n"},
                                f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto* v = FindVar(design, "top", "v");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->width, 3u);
}

TEST(SeparateCompilationUnits, PrimitiveOfOneUnitInstantiatedInAnother) {
  ElabFixture f;
  auto* design = ElaborateUnits({"primitive myudp(output q, input d, e);\n"
                                 "  table\n"
                                 "    0 0 : 0;\n"
                                 "    0 1 : 0;\n"
                                 "    1 0 : 0;\n"
                                 "    1 1 : 1;\n"
                                 "  endtable\n"
                                 "endprimitive\n",
                                 "module top;\n"
                                 "  wire q;\n"
                                 "  logic d, e;\n"
                                 "  myudp (q, d, e);\n"
                                 "endmodule\n"},
                                f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ASSERT_EQ(design->top_modules.size(), 1u);
  const auto* top = design->top_modules[0];
  ASSERT_EQ(top->udp_insts.size(), 1u);
  ASSERT_NE(top->udp_insts[0].decl, nullptr);
  EXPECT_EQ(top->udp_insts[0].decl->name, "myudp");
}

TEST(SeparateCompilationUnits, InterfaceOfOneUnitInstantiatedInAnother) {
  ElabFixture f;
  auto* design = ElaborateUnits({"interface ifc;\n"
                                 "  logic s;\n"
                                 "endinterface\n",
                                 "module top;\n"
                                 "  ifc i();\n"
                                 "endmodule\n"},
                                f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto* top = design->top_modules[0];
  ASSERT_EQ(top->children.size(), 1u);
  EXPECT_EQ(top->children[0].inst_name, "i");
  ASSERT_NE(top->children[0].resolved, nullptr);
  EXPECT_EQ(top->children[0].resolved->name, "ifc");
  EXPECT_TRUE(top->children[0].resolved->is_interface);
}

TEST(SeparateCompilationUnits, ProgramOfOneUnitInstantiatedInAnother) {
  ElabFixture f;
  auto* design = ElaborateUnits({"program prg;\n"
                                 "  int n;\n"
                                 "endprogram\n",
                                 "module top;\n"
                                 "  prg p();\n"
                                 "endmodule\n"},
                                f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto* top = design->top_modules[0];
  ASSERT_EQ(top->children.size(), 1u);
  EXPECT_EQ(top->children[0].inst_name, "p");
  ASSERT_NE(top->children[0].resolved, nullptr);
  EXPECT_EQ(top->children[0].resolved->name, "prg");
  EXPECT_TRUE(top->children[0].resolved->is_program);
}

TEST(SeparateCompilationUnits, CheckerOfAnotherUnitsScopeIsNotVisible) {
  ElabFixture f;
  ElaborateUnits({"checker chk(input logic x);\n"
                  "endchecker\n"
                  "module a; endmodule\n",
                  "module top;\n"
                  "  logic v;\n"
                  "  chk c(v);\n"
                  "endmodule\n"},
                 f, "top");
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "unknown module 'chk'", 3, "23.3.2"));

  ElabFixture g;
  auto* design = ElaborateUnits({"module a; endmodule\n",
                                 "checker chk(input logic x);\n"
                                 "endchecker\n"
                                 "module top;\n"
                                 "  logic v;\n"
                                 "  chk c(v);\n"
                                 "endmodule\n"},
                                g, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(g.has_errors);
}

TEST(SeparateCompilationUnits, AnotherUnitsTypedefIsNotAType) {
  ElabFixture f;
  ElaborateUnits({"typedef logic [3:0] t;\n"
                  "module a; endmodule\n",
                  "module top;\n"
                  "  t v;\n"
                  "endmodule\n"},
                 f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "declaration of type 't' does not precede", 2,
                            "6.18"));
}

TEST(SeparateCompilationUnits, AnotherUnitsClassIsNotAType) {
  ElabFixture f;
  ElaborateUnits({"class C;\n"
                  "endclass\n"
                  "module a; endmodule\n",
                  "module top;\n"
                  "  C h;\n"
                  "endmodule\n"},
                 f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "declaration of type 'C' does not precede", 2,
                            "6.18"));
}

TEST(SeparateCompilationUnits, AnotherUnitsFunctionAndTaskAreUndeclared) {
  ElabFixture f;
  ElaborateUnits({"function void fn();\n"
                  "endfunction\n"
                  "task tk;\n"
                  "endtask\n"
                  "module a; endmodule\n",
                  "module top;\n"
                  "  initial fn();\n"
                  "  initial tk();\n"
                  "endmodule\n"},
                 f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "undeclared identifier 'fn'",
                            2, "23.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "undeclared identifier 'tk'",
                            3, "23.9"));
}

TEST(SeparateCompilationUnits, AnotherUnitsParameterIsUnresolved) {
  ElabFixture f;
  ElaborateUnits({"localparam int W = 8;\n"
                  "module a; endmodule\n",
                  "module top;\n"
                  "  int y = W;\n"
                  "endmodule\n"},
                 f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "reference to unresolved identifier 'W'", 2,
                            "23.9"));
}

TEST(SeparateCompilationUnits,
     DISABLED_AnotherUnitsParameterInADimensionIsUnresolved) {
  ElabFixture f;
  ElaborateUnits({"localparam int W = 8;\n"
                  "module a; endmodule\n",
                  "module top;\n"
                  "  logic [W-1:0] v;\n"
                  "endmodule\n"},
                 f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "reference to unresolved identifier 'W'", 2,
                            "23.9"));
}

TEST(SeparateCompilationUnits, AUnitsNetDeclarationAssignmentIsReported) {
  ElabFixture f;
  ElaborateUnits({"module top;\n"
                  "  child c();\n"
                  "endmodule\n",
                  "wire w = 1'b1;\n"
                  "module child; endmodule\n"},
                 f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "a net declaration with an implicit continuous "
                            "assignment cannot stand in the compilation-unit "
                            "scope",
                            1, "3.12.1"));
}

TEST(SeparateCompilationUnits, ProceduralAssignmentToItsOwnUnitsNet) {
  ElabFixture f;
  ElaborateUnits({"module top;\n"
                  "  child c();\n"
                  "endmodule\n",
                  "wire w;\n"
                  "module child;\n"
                  "  initial w = 1'b1;\n"
                  "endmodule\n"},
                 f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net 'w' cannot be the target of a procedural", 3,
                            "10.4"));
}

TEST(SeparateCompilationUnits,
     DISABLED_AnotherUnitsFunctionInAnExpressionIsUndeclared) {
  ElabFixture f;
  ElaborateUnits({"function int g();\n  return 2;\nendfunction\n"
                  "module a; endmodule\n",
                  "module top;\n  int x;\n  initial x = g();\nendmodule\n"},
                 f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "undeclared identifier 'g'",
                            3, "23.9"));
}

TEST(SeparateCompilationUnits,
     AnInstanceFromAnotherUnitDoesNotReachTheParentsUnit) {
  ElabFixture f;
  ElaborateUnits({"task tk;\nendtask\nmodule top;\n  child c();\nendmodule\n",
                  "module child;\n  initial tk;\nendmodule\n"},
                 f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "undeclared identifier 'tk'",
                            2, "23.9"));
}

TEST(SeparateCompilationUnits, EachUnitsInheritanceCycleIsReported) {
  ElabFixture f;
  ElaborateUnits({"class A extends B; endclass\n"
                  "class B extends A; endclass\n"
                  "module other; endmodule\n",
                  "class Root; int v [2]; endclass\n"
                  "class Leaf extends Root; endclass\n"
                  "class A extends B; int a [2] = '{1, 2}; endclass\n"
                  "class B extends A; endclass\n"
                  "module top; endmodule\n"},
                 f, "top");
  for (uint32_t line : {1u, 3u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "class 'A' inherits from itself", line, "8.13"))
        << line;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 2u) << ErrorsOf(f.diag.Diagnostics());
}

TEST(SeparateCompilationUnits, ABaseClassIsTheOneOfItsOwnUnit) {
  ElabFixture f;
  ElaborateUnits({"class :final B; endclass\n"
                  "module other; endmodule\n",
                  "class B; endclass\n"
                  "class D extends B; endclass\n"
                  "module top; endmodule\n"},
                 f, "top");
  EXPECT_EQ(f.diag.ErrorCount(), 0u) << ErrorsOf(f.diag.Diagnostics());

  ElabFixture final_base;
  ElaborateUnits({"class B; endclass\n"
                  "module other; endmodule\n",
                  "class :final B; endclass\n"
                  "class D extends B; endclass\n"
                  "module top; endmodule\n"},
                 final_base, "top");
  EXPECT_TRUE(ReportedError(final_base.diag.Diagnostics(),
                            "cannot extend a class declared ':final'", 2,
                            "8.13"));
}

TEST(SeparateCompilationUnits, BasesTakenFromPackagesMakeNoCycleAcrossUnits) {
  ElabFixture f;
  ElaborateUnits({"package p; class B; endclass endpackage\n"
                  "import p::*;\n"
                  "class A extends B; endclass\n"
                  "module other; endmodule\n",
                  "package q; class A; endclass endpackage\n"
                  "import q::*;\n"
                  "class B extends A; endclass\n"
                  "module top; endmodule\n"},
                 f, "top");
  EXPECT_EQ(f.diag.ErrorCount(), 0u) << ErrorsOf(f.diag.Diagnostics());
}

TEST(SeparateCompilationUnits, APackagesClassNeverExtendsAnotherUnitsClass) {
  const std::string kPackage =
      "package P;\n"
      "  class A extends B;\n"
      "  endclass\n"
      "endpackage\n"
      "class B;\n"
      "endclass\n";
  ElabFixture assigned;
  ElaborateUnits({kPackage,
                  "class B extends P::A;\n"
                  "endclass\n"
                  "module top;\n"
                  "  B b;\n"
                  "  initial b.nope = '{1, 2};\n"
                  "endmodule\n"},
                 assigned, "top");
  EXPECT_TRUE(ReportedError(assigned.diag.Diagnostics(),
                            "class 'B' has no member named 'nope'", 5, "8.5"));
  ElabFixture called;
  ElaborateUnits({kPackage,
                  "class B extends P::A;\n"
                  "endclass\n"
                  "module top;\n"
                  "  class K extends B;\n"
                  "    int q [$];\n"
                  "  endclass\n"
                  "  K b;\n"
                  "  initial b.q.delete(b.nope.size());\n"
                  "endmodule\n"},
                 called, "top");
  EXPECT_TRUE(ReportedError(called.diag.Diagnostics(),
                            "class 'K' has no member named 'nope'", 8, "8.5"));
}

TEST(SeparateCompilationUnits, StructuresAtOnePlaceOfTwoFilesAreTwoTypes) {
  ElabFixture f;
  ElaborateUnits({"package p;\n"
                  "  typedef struct { int a; } s_t;\n"
                  "endpackage\n",
                  "module top;\n"
                  "  typedef struct { int a; } t_t;\n"
                  "  p::s_t x, z;\n"
                  "  t_t y;\n"
                  "  initial x = y;\n"
                  "  initial x = z;\n"
                  "endmodule\n"},
                 f, "top");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "assignment between non-equivalent aggregate types", {5},
                 "6.22.2");
}

TEST(SeparateCompilationUnits, AClassArgumentReadsTheConstantOfItsOwnUnit) {
  const std::string kClass =
      "class c_t #(int K = 0);\n"
      "  typedef struct { int a; } u_t;\n"
      "  u_t u;\n"
      "endclass\n";
  const std::string kHandles =
      "  c_t #(N) x = new;\n"
      "  c_t #(1) y = new;\n"
      "  c_t #(2) z = new;\n";
  ElabFixture f;
  ElaborateUnits(
      {"parameter int N = 1;\n" + kClass + "module one;\n" + kHandles +
           "  initial x.u = y.u;\n"
           "  initial x.u = z.u;\n"
           "endmodule\n",
       "parameter int N = 2;\n" + kClass + "module two;\n" + kHandles +
           "  initial x.u = z.u;\n"
           "  initial begin\n"
           "    x.u = y.u;\n"
           "  end\n"
           "endmodule\n"
           "module top;\n"
           "  one a();\n"
           "  two b();\n"
           "endmodule\n"},
      f, "top");
  EXPECT_EQ(f.diag.ErrorCount(), 2U);
  for (const uint32_t kLine : {11U, 12U}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "assignment between non-equivalent aggregate types", kLine, "6.22.2"))
        << kLine;
  }
}

TEST(SeparateCompilationUnits,
     AnOverridesArgumentFromAnotherFileIsAnotherType) {
  ElabFixture f;
  ElaborateUnits({"package p;\n"
                  "  typedef struct { int a; } s_t;\n"
                  "  class base_t;\n"
                  "    virtual function void f(s_t x);\n"
                  "    endfunction\n"
                  "  endclass\n"
                  "endpackage\n",
                  "package q;\n"
                  "  typedef struct { int a; } s_t;\n"
                  "  class same_t extends p::base_t;\n"
                  "    virtual function void f(p::s_t x);\n"
                  "    endfunction\n"
                  "  endclass\n"
                  "  class other_t extends p::base_t;\n"
                  "    virtual function void f(s_t x);\n"
                  "    endfunction\n"
                  "  endclass\n"
                  "endpackage\n"
                  "module top;\n"
                  "endmodule\n"},
                 f, "top");
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "virtual method override argument 'x' has mismatched type", 8, "8.20"));
}

TEST(SeparateCompilationUnits, EachFilesOwnTypedefTypesItsOverride) {
  ElabFixture f;
  ElaborateUnits({"package p;\n"
                  "  typedef struct { int a; } s_t;\n"
                  "  class base_t;\n"
                  "    virtual function void f(s_t x);\n"
                  "    endfunction\n"
                  "  endclass\n"
                  "endpackage\n"
                  "typedef p::s_t a_t;\n"
                  "class like_t extends p::base_t;\n"
                  "  virtual function void f(a_t x);\n"
                  "  endfunction\n"
                  "endclass\n",
                  "typedef struct { int a; } a_t;\n"
                  "class unlike_t extends p::base_t;\n"
                  "  virtual function void f(a_t x);\n"
                  "  endfunction\n"
                  "endclass\n"
                  "module top;\n"
                  "endmodule\n"},
                 f, "top");
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "virtual method override argument 'x' has mismatched type", 3, "8.20"));
}

TEST(SeparateCompilationUnits, AClassOfAModuleAroundReadsItsOwnFilesConstant) {
  ElabFixture f;
  ElaborateUnits({R"(parameter int K = 1;
interface other_if;
endinterface
module other;
endmodule
)",
                  R"(parameter int K = 2;
class c_t #(int N = 0);
  typedef struct { int a; } s_t;
  s_t s;
endclass
interface a_if;
  class h_t;
    c_t #(K) x = new;
    c_t #(2) y = new;
    c_t #(1) z = new;
  endclass
  interface n_if;
    h_t h = new;
    initial begin
      h.x.s = h.y.s;
      h.x.s = h.z.s;
    end
  endinterface
  n_if n();
endinterface
module t;
  class h_t;
    c_t #(K) x = new;
    c_t #(2) y = new;
    c_t #(1) z = new;
  endclass
  module m;
    class g_t;
      c_t #(K) x = new;
      c_t #(2) y = new;
      c_t #(1) z = new;
    endclass
    module n;
      h_t h = new;
      g_t g = new;
      initial begin
        h.x.s = h.y.s;
        g.x.s = g.y.s;
        h.x.s = h.z.s;
        g.x.s = g.z.s;
      end
    endmodule
    n i();
  endmodule
  m i();
  a_if a();
endmodule
)"},
                 f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 3U);
  for (const int kLine : {16, 39, 40}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "assignment between non-equivalent aggregate types", kLine, "6.22.2"))
        << kLine;
  }
}

}  // namespace
