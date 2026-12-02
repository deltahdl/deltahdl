#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(HierarchicalNameFormat, APackageSubroutineReachedEachWayNamesThePackage) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pkg;\n"
                       "  function void pf();\n"
                       "    $display(\"%m\");\n"
                       "  endfunction\n"
                       "  task pt();\n"
                       "    $display(\"%m\");\n"
                       "  endtask\n"
                       "endpackage\n"
                       "module chip;\n"
                       "  import pkg::*;\n"
                       "  initial begin : b\n"
                       "    pkg::pf();\n"
                       "    pf();\n"
                       "    pkg::pt();\n"
                       "    pt();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "pkg::pf\npkg::pf\npkg::pt\npkg::pt\n");
}

TEST(HierarchicalNameFormat, APackageSubroutineIsNamedTheSameFromEveryCaller) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pkg;\n"
                       "  function void pf();\n"
                       "    $display(\"%m\");\n"
                       "  endfunction\n"
                       "endpackage\n"
                       "module leaf;\n"
                       "  initial #1 pkg::pf();\n"
                       "endmodule\n"
                       "module chip;\n"
                       "  function void f();\n"
                       "    pkg::pf();\n"
                       "  endfunction\n"
                       "  leaf u();\n"
                       "  initial begin\n"
                       "    pkg::pf();\n"
                       "    #2 f();\n"
                       "  end\n"
                       "  if (1) begin : g\n"
                       "    initial #3 pkg::pf();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "pkg::pf\npkg::pf\npkg::pf\npkg::pf\n");
}

TEST(HierarchicalNameFormat, ABlockOrForkInAPackageSubroutineIsNamedUnderIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pkg;\n"
                       "  function void pf();\n"
                       "    begin : b\n"
                       "      $display(\"%m\");\n"
                       "    end\n"
                       "  endfunction\n"
                       "  function void pg();\n"
                       "    pf();\n"
                       "    $display(\"%m\");\n"
                       "  endfunction\n"
                       "  task pt();\n"
                       "    fork : f\n"
                       "      $display(\"%m\");\n"
                       "    join\n"
                       "    fork\n"
                       "      $display(\"%m\");\n"
                       "    join\n"
                       "  endtask\n"
                       "endpackage\n"
                       "module chip;\n"
                       "  initial begin : ib\n"
                       "    pkg::pg();\n"
                       "    pkg::pt();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "pkg::pf.b\npkg::pg\npkg::pt.f\npkg::pt\n");
}

TEST(HierarchicalNameFormat, ACompilationUnitSubroutineNamesTheUnit) {
  SimFixture f;
  EXPECT_EQ(RunCapture("function void uf();\n"
                       "  $display(\"%m\");\n"
                       "endfunction\n"
                       "task ut();\n"
                       "  $display(\"%m\");\n"
                       "endtask\n"
                       "module chip;\n"
                       "  initial begin : b\n"
                       "    uf();\n"
                       "    $unit::uf();\n"
                       "    ut();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "$unit::uf\n$unit::uf\n$unit::ut\n");
}

TEST(HierarchicalNameFormat,
     APackageVariableInitializerNamesThePackageFunctionItCalls) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pkg;\n"
                       "  function string nm();\n"
                       "    return $sformatf(\"%m\");\n"
                       "  endfunction\n"
                       "  string s = nm();\n"
                       "endpackage\n"
                       "module chip;\n"
                       "  initial $display(\"%s\", pkg::s);\n"
                       "endmodule\n",
                       f),
            "pkg::nm\n");
}

TEST(HierarchicalNameFormat,
     ALabelledAssertionInAPackageFunctionNamesTheFunction) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pkg;\n"
                       "  function void pf();\n"
                       "    i: assert (1) $display(\"%m\");\n"
                       "    a: assert #0 (1) $display(\"%m\");\n"
                       "    c: assert final (1) $display(\"%m\");\n"
                       "  endfunction\n"
                       "endpackage\n"
                       "module chip;\n"
                       "  initial begin : b\n"
                       "    pkg::pf();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "pkg::pf.i\npkg::pf.a\npkg::pf.c\n");
}

TEST(HierarchicalNameFormat,
     ADeferredAssertionInAModuleSubroutineNamesTheSubroutine) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  function void fn();\n"
                       "    a: assert #0 (1) $display(\"%m\");\n"
                       "    c: assert final (1) $display(\"%m\");\n"
                       "  endfunction\n"
                       "  task tk();\n"
                       "    t: assert #0 (1) $display(\"%m\");\n"
                       "  endtask\n"
                       "  initial begin : b\n"
                       "    fn();\n"
                       "    tk();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.fn.a\nchip.tk.t\nchip.fn.c\n");
}

TEST(HierarchicalNameFormat, AnArgumentOfACallInANamedBlockIsNamedByTheBlock) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pkg;\n"
                       "  function string pf(input string s);\n"
                       "    return s;\n"
                       "  endfunction\n"
                       "endpackage\n"
                       "function string uf(input string s);\n"
                       "  return s;\n"
                       "endfunction\n"
                       "module chip;\n"
                       "  import pkg::*;\n"
                       "  class C;\n"
                       "    function string m(input string s);\n"
                       "      return s;\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  C h = new;\n"
                       "  function string f(input string s);\n"
                       "    return s;\n"
                       "  endfunction\n"
                       "  task t(input string s);\n"
                       "    $display(\"%s\", s);\n"
                       "  endtask\n"
                       "  function void g();\n"
                       "    begin : gb\n"
                       "      $display(\"%s\", f($sformatf(\"%m\")));\n"
                       "    end\n"
                       "  endfunction\n"
                       "  initial begin : b\n"
                       "    $display(\"%s\", pkg::pf($sformatf(\"%m\")));\n"
                       "    $display(\"%s\", pf($sformatf(\"%m\")));\n"
                       "    $display(\"%s\", uf($sformatf(\"%m\")));\n"
                       "    $display(\"%s\", f($sformatf(\"%m\")));\n"
                       "    $display(\"%s\", h.m($sformatf(\"%m\")));\n"
                       "    t($sformatf(\"%m\"));\n"
                       "    g();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.b\nchip.b\nchip.b\nchip.b\nchip.b\nchip.b\nchip.g.gb\n");
}

TEST(HierarchicalNameFormat, AMethodReachedEachWayNamesItsClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  class C;\n"
                       "    rand int r;\n"
                       "    function new();\n"
                       "      $display(\"%m\");\n"
                       "    endfunction\n"
                       "    function void im();\n"
                       "      $display(\"%m\");\n"
                       "    endfunction\n"
                       "    task tm();\n"
                       "      $display(\"%m\");\n"
                       "    endtask\n"
                       "    function void caller();\n"
                       "      im();\n"
                       "      this.im();\n"
                       "    endfunction\n"
                       "    extern function void em();\n"
                       "    function void pre_randomize();\n"
                       "      $display(\"%m\");\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  function void C::em();\n"
                       "    $display(\"%m\");\n"
                       "  endfunction\n"
                       "  initial begin : b\n"
                       "    C h;\n"
                       "    h = new;\n"
                       "    h.im();\n"
                       "    h.tm();\n"
                       "    h.caller();\n"
                       "    h.em();\n"
                       "    void'(h.randomize());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.C::new\nchip.C::im\nchip.C::tm\nchip.C::im\nchip.C::im\n"
            "chip.C::em\nchip.C::pre_randomize\n");
}

TEST(HierarchicalNameFormat,
     AnInheritedOrOverriddenMethodNamesTheClassThatDeclaresIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  class B;\n"
                       "    function void bm();\n"
                       "      $display(\"%m\");\n"
                       "    endfunction\n"
                       "    virtual function void vm();\n"
                       "      $display(\"%m\");\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  class D extends B;\n"
                       "    virtual function void vm();\n"
                       "      super.vm();\n"
                       "      $display(\"%m\");\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  initial begin\n"
                       "    D d;\n"
                       "    B b;\n"
                       "    d = new;\n"
                       "    b = d;\n"
                       "    d.bm();\n"
                       "    b.vm();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.B::bm\nchip.B::vm\nchip.D::vm\n");
}

TEST(HierarchicalNameFormat, ABlockForkOrAssertionInAMethodIsNamedUnderIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  class C;\n"
                       "    function void im();\n"
                       "      begin : b\n"
                       "        $display(\"%m\");\n"
                       "      end\n"
                       "      a: assert #0 (1) $display(\"%m\");\n"
                       "    endfunction\n"
                       "    task tm();\n"
                       "      fork : f\n"
                       "        $display(\"%m\");\n"
                       "      join\n"
                       "      fork\n"
                       "        $display(\"%m\");\n"
                       "      join\n"
                       "    endtask\n"
                       "  endclass\n"
                       "  initial begin : ib\n"
                       "    C h;\n"
                       "    h = new;\n"
                       "    h.im();\n"
                       "    #1 h.tm();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.C::im.b\nchip.C::im.a\nchip.C::tm.f\nchip.C::tm\n");
}

TEST(HierarchicalNameFormat, AClassInAPackageOrTheUnitNamesThatScope) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pkg;\n"
                       "  class K;\n"
                       "    static function void sm();\n"
                       "      $display(\"%m\");\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "endpackage\n"
                       "class U;\n"
                       "  static function void sm();\n"
                       "    $display(\"%m\");\n"
                       "  endfunction\n"
                       "endclass\n"
                       "module chip;\n"
                       "  initial begin\n"
                       "    pkg::K::sm();\n"
                       "    U::sm();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "pkg::K::sm\n$unit::U::sm\n");
}

TEST(HierarchicalNameFormat, AParameterizedClassIsNamedByItsDeclaration) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  class P #(int N = 0);\n"
                       "    static function void sm();\n"
                       "      $display(\"%m %0d\", N);\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  typedef P#(2) P2;\n"
                       "  initial begin\n"
                       "    P#(1)::sm();\n"
                       "    P2::sm();\n"
                       "    P#()::sm();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.P::sm 1\nchip.P::sm 2\nchip.P::sm 0\n");
}

TEST(HierarchicalNameFormat, ANestedClassIsNamedThroughItsEnclosingClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  class O;\n"
                       "    class I;\n"
                       "      static function void m();\n"
                       "        $display(\"%m\");\n"
                       "      endfunction\n"
                       "    endclass\n"
                       "  endclass\n"
                       "  initial O::I::m();\n"
                       "endmodule\n",
                       f),
            "chip.O::I::m\n");
}

TEST(HierarchicalNameFormat, AClassInEachPlaceIsNamedUnderThatPlace) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface ifc;\n"
                       "  class CI;\n"
                       "    static function void m();\n"
                       "      $display(\"%m\");\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  initial #1 CI::m();\n"
                       "endinterface\n"
                       "program prg;\n"
                       "  class CP;\n"
                       "    static function void m();\n"
                       "      $display(\"%m\");\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  initial #6 CP::m();\n"
                       "endprogram\n"
                       "module leaf;\n"
                       "  class CL;\n"
                       "    static function void m();\n"
                       "      $display(\"%m\");\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  initial #3 CL::m();\n"
                       "endmodule\n"
                       "module chip;\n"
                       "  ifc u();\n"
                       "  prg p();\n"
                       "  leaf l();\n"
                       "  if (1) begin : g\n"
                       "    class CG;\n"
                       "      static function void m();\n"
                       "        $display(\"%m\");\n"
                       "      endfunction\n"
                       "    endclass\n"
                       "    initial #4 CG::m();\n"
                       "  end\n"
                       "  class CM;\n"
                       "    static function void m();\n"
                       "      $display(\"%m\");\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  if (1) begin : h\n"
                       "    initial #5 CM::m();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.u.CI::m\nchip.l.CL::m\nchip.g.CG::m\nchip.CM::m\n"
            "chip.p.CP::m\n");
}

TEST(HierarchicalNameFormat, ASubroutineCalledFromAMethodIsNamedByItself) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pkg;\n"
                       "  function void pf();\n"
                       "    $display(\"%m\");\n"
                       "  endfunction\n"
                       "endpackage\n"
                       "module chip;\n"
                       "  function void f();\n"
                       "    $display(\"%m\");\n"
                       "  endfunction\n"
                       "  class C;\n"
                       "    static function void cm();\n"
                       "      f();\n"
                       "      pkg::pf();\n"
                       "      $display(\"%m\");\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  initial C::cm();\n"
                       "endmodule\n",
                       f),
            "chip.f\npkg::pf\nchip.C::cm\n");
}

TEST(HierarchicalNameFormat, AStrobeInAPackageFunctionOrMethodNamesIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pkg;\n"
                       "  function void pf();\n"
                       "    $strobe(\"%m\");\n"
                       "  endfunction\n"
                       "endpackage\n"
                       "module chip;\n"
                       "  class C;\n"
                       "    static function void sm();\n"
                       "      $strobe(\"%m\");\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  initial begin : b\n"
                       "    pkg::pf();\n"
                       "    C::sm();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "pkg::pf\nchip.C::sm\n");
}

}  // namespace
