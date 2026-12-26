#include <gtest/gtest.h>

#include <cstddef>
#include <deque>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "elaborator/rtlir.h"
#include "fixture_simulator.h"
#include "fixture_vpi_run.h"
#include "parser/ast_expr.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_design_attach_build.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class CallsOutsideProcedures : public VpiDesignRun {
 protected:
  void SetUp() override {
    VpiDesignRun::SetUp();
    s_vpi_systf_data data = {};
    data.type = vpiSysFunc;
    data.sysfunctype = vpiIntFunc;
    data.tfname = VpiText("$sf");
    data.calltf = &VpiDesignRunCalltf;
    sf_ = vpi_register_systf(&data);
    ASSERT_NE(sf_, nullptr);
  }

  static void ExpectFunctionCall(vpiHandle call, const char* name,
                                 vpiHandle scope) {
    ASSERT_NE(call, nullptr);
    EXPECT_EQ(vpi_get(vpiType, call), vpiFuncCall);
    EXPECT_STREQ(vpi_get_str(vpiName, call), name);
    EXPECT_EQ(VpiObjectOf(vpi_handle(vpiScope, call)), VpiObjectOf(scope));
    vpiHandle function = vpi_handle(vpiFunction, call);
    ASSERT_NE(function, nullptr);
    EXPECT_STREQ(vpi_get_str(vpiName, function), name);
  }

  void ExpectSystemCall(vpiHandle call, vpiHandle scope) const {
    ASSERT_NE(call, nullptr);
    EXPECT_EQ(vpi_get(vpiType, call), vpiSysFuncCall);
    EXPECT_STREQ(vpi_get_str(vpiName, call), "$sf");
    EXPECT_EQ(VpiObjectOf(vpi_handle(vpiScope, call)), VpiObjectOf(scope));
    EXPECT_EQ(vpi_get(vpiUserDefn, call), 1);
    EXPECT_EQ(VpiObjectOf(vpi_handle(vpiUserSystf, call)), VpiObjectOf(sf_));
  }

  static vpiHandle HighConnOf(const std::string& name) {
    const std::vector<vpiHandle> kPorts = ObjectsOf(vpiPort, By(name));
    return kPorts.empty() ? nullptr : vpi_handle(vpiHighConn, kPorts[0]);
  }

  static vpiHandle OperandOf(vpiHandle op, std::size_t n) {
    const std::vector<vpiHandle> kOperands = OperandsOf(op);
    return n < kOperands.size() ? kOperands[n] : nullptr;
  }

  vpiHandle sf_ = nullptr;
};

TEST_F(CallsOutsideProcedures, APortConnectionsCallIsShaped) {
  Run("module sub(input logic [31:0] a); endmodule\n"
      "module top; int x;\n"
      "  function automatic int f(int v); return v; endfunction\n"
      "  sub u (.a(f(x)));\n"
      "  sub w (.a($sf(x)));\n"
      "endmodule\n");
  ExpectFunctionCall(HighConnOf("top.u"), "f", By("top"));
  ExpectSystemCall(HighConnOf("top.w"), By("top"));
}

TEST_F(CallsOutsideProcedures, APrimitiveTerminalsCallIsShaped) {
  Run("module top; wire y, z; logic b;\n"
      "  function automatic logic f(logic v); return v; endfunction\n"
      "  and g (y, f(b), b);\n"
      "  or h (z, $sf(b), b);\n"
      "endmodule\n");
  const auto kInputOf = [](const char* gate) {
    const std::vector<vpiHandle> kTerms =
        ObjectsOf(vpiPrimTerm, Named(vpiPrimitive, By("top"), gate));
    return kTerms.size() > 1 ? vpi_handle(vpiExpr, kTerms[1]) : nullptr;
  };
  ExpectFunctionCall(kInputOf("g"), "f", By("top"));
  ExpectSystemCall(kInputOf("h"), By("top"));
}

TEST_F(CallsOutsideProcedures, AClockingBlocksCallIsShaped) {
  Run("module top; logic clk;\n"
      "  function automatic logic f(logic v); return v; endfunction\n"
      "  clocking cb @(posedge f(clk)); endclocking\n"
      "  clocking cs @(posedge $sf(clk)); endclocking\n"
      "endmodule\n");
  const auto kEdgeOf = [](vpiHandle block) {
    vpiHandle event = vpi_handle(vpiClockingEvent, block);
    return OperandOf(
        event == nullptr ? nullptr : vpi_handle(vpiCondition, event), 0);
  };
  vpiHandle cb = Named(vpiClockingBlock, By("top"), "cb");
  vpiHandle cs = Named(vpiClockingBlock, By("top"), "cs");
  ASSERT_NE(cb, nullptr);
  ASSERT_NE(cs, nullptr);
  ExpectFunctionCall(kEdgeOf(cb), "f", cb);
  ExpectSystemCall(kEdgeOf(cs), cs);
}

TEST_F(CallsOutsideProcedures, AConstraintsCallIsShaped) {
  Run("module top;\n"
      "  function automatic int f(int v); return v; endfunction\n"
      "  class C; rand int x; constraint c { x < f(5); x > $sf(1); }\n"
      "  endclass\n"
      "endmodule\n");
  vpiHandle defn = Named(vpiClassDefn, By("top"), "C");
  ASSERT_NE(defn, nullptr);
  const std::vector<vpiHandle> kItems =
      ObjectsOf(vpiConstraintItem, Named(vpiConstraint, defn, "c"));
  ASSERT_EQ(kItems.size(), 2U);
  ExpectFunctionCall(OperandOf(kItems[0], 1), "f", defn);
  ExpectSystemCall(OperandOf(kItems[1], 1), defn);
}

TEST_F(CallsOutsideProcedures, APackagePropertysCallIsShaped) {
  Run("package pk;\n"
      "  function automatic int f(int v); return v; endfunction\n"
      "  property q(x); f(x) == $sf(x); endproperty\n"
      "endpackage\n"
      "module top; endmodule\n");
  vpiHandle pk = By("pk");
  ASSERT_NE(pk, nullptr);
  vpiHandle spec = vpi_handle(vpiPropertySpec, Named(vpiPropertyDecl, pk, "q"));
  ASSERT_NE(spec, nullptr);
  vpiHandle equality = vpi_handle(vpiPropertyExpr, spec);
  ExpectFunctionCall(OperandOf(equality, 0), "f", pk);
  ExpectSystemCall(OperandOf(equality, 1), pk);
}

TEST_F(CallsOutsideProcedures, APackageClasssConstraintFindsItsCallee) {
  Run("package pk;\n"
      "  function automatic int f(int v); return v; endfunction\n"
      "  class C; rand int x; constraint c { x < f(5); } endclass\n"
      "endpackage\n"
      "module top; endmodule\n");
  vpiHandle defn = Named(vpiClassDefn, By("pk"), "C");
  ASSERT_NE(defn, nullptr);
  const std::vector<vpiHandle> kItems =
      ObjectsOf(vpiConstraintItem, Named(vpiConstraint, defn, "c"));
  ASSERT_EQ(kItems.size(), 1U);
  ExpectFunctionCall(OperandOf(kItems[0], 1), "f", defn);
}

TEST_F(CallsOutsideProcedures, DISABLED_AModportPortsCallReachesNone) {
  Run("interface ifc; int a;\n"
      "  function automatic int f(int v); return v; endfunction\n"
      "  modport mp (input .i(f(a)), input .j($sf(a)));\n"
      "endinterface\n"
      "module top; ifc u (); endmodule\n");
  vpiHandle u = By("top.u");
  ASSERT_NE(u, nullptr);
  const std::vector<vpiHandle> kDecls =
      ObjectsOf(vpiIODecl, Named(vpiModport, u, "mp"));
  ASSERT_EQ(kDecls.size(), 2U);
  EXPECT_EQ(vpi_handle(vpiExpr, kDecls[0]), nullptr);
  EXPECT_EQ(vpi_handle(vpiExpr, kDecls[1]), nullptr);
}

TEST_F(CallsOutsideProcedures, AnExtendsClausesCallIsShaped) {
  Run("module top;\n"
      "  function automatic int f(int v); return v; endfunction\n"
      "  class B; function new(int n); endfunction endclass\n"
      "  class D extends B(f(1)); endclass\n"
      "  class E extends B($sf(1)); endclass\n"
      "endmodule\n");
  const auto kPassed = [](vpiHandle defn) {
    const std::vector<vpiHandle> kArgs =
        ObjectsOf(vpiArgument, vpi_handle(vpiExtends, defn));
    return kArgs.empty() ? nullptr : kArgs[0];
  };
  vpiHandle d = Named(vpiClassDefn, By("top"), "D");
  vpiHandle e = Named(vpiClassDefn, By("top"), "E");
  ASSERT_NE(d, nullptr);
  ASSERT_NE(e, nullptr);
  ExpectFunctionCall(kPassed(d), "f", d);
  ExpectSystemCall(kPassed(e), e);
}

TEST_F(CallsOutsideProcedures, APackagesCallFindsAnImportedFunction) {
  Run("package p;\n"
      "  function automatic int g(int v); return v; endfunction\n"
      "  function automatic int h(int v); return v; endfunction\n"
      "endpackage\n"
      "package r; function automatic int k(int v); return v; endfunction\n"
      "endpackage\n"
      "package q; import p::h; import r::*; import p::*;\n"
      "  function automatic int own(int v); return v; endfunction\n"
      "  property s(x); g(x) == own(x) + h(x); endproperty\n"
      "endpackage\n"
      "module top; endmodule\n");
  vpiHandle q = By("q");
  ASSERT_NE(q, nullptr);
  vpiHandle spec = vpi_handle(vpiPropertySpec, Named(vpiPropertyDecl, q, "s"));
  ASSERT_NE(spec, nullptr);
  vpiHandle equality = vpi_handle(vpiPropertyExpr, spec);
  ExpectFunctionCall(OperandOf(equality, 0), "g", q);
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiFunction, OperandOf(equality, 0))),
            VpiObjectOf(Named(vpiTaskFunc, By("p"), "g")));
  vpiHandle sum = OperandOf(equality, 1);
  ExpectFunctionCall(OperandOf(sum, 0), "own", q);
  ExpectFunctionCall(OperandOf(sum, 1), "h", q);
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiFunction, OperandOf(sum, 1))),
            VpiObjectOf(Named(vpiTaskFunc, By("p"), "h")));
}

TEST_F(CallsOutsideProcedures, AConstraintsCallOfItsClasssMethodReachesIt) {
  Run("module top;\n"
      "  class B; function int g(); return 2; endfunction endclass\n"
      "  class C extends B; rand int x;\n"
      "    function int m(); return 1; endfunction\n"
      "    constraint c { x < m(); x > g(); }\n"
      "  endclass\n"
      "endmodule\n");
  vpiHandle b = Named(vpiClassDefn, By("top"), "B");
  vpiHandle c = Named(vpiClassDefn, By("top"), "C");
  ASSERT_NE(c, nullptr);
  const std::vector<vpiHandle> kItems =
      ObjectsOf(vpiConstraintItem, Named(vpiConstraint, c, "c"));
  ASSERT_EQ(kItems.size(), 2U);
  vpiHandle own = OperandOf(kItems[0], 1);
  vpiHandle inherited = OperandOf(kItems[1], 1);
  ASSERT_NE(own, nullptr);
  ASSERT_NE(inherited, nullptr);
  EXPECT_EQ(vpi_get(vpiType, own), vpiMethodFuncCall);
  EXPECT_STREQ(vpi_get_str(vpiName, own), "m");
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiScope, own)), VpiObjectOf(c));
  EXPECT_EQ(vpi_handle(vpiPrefix, own), nullptr);
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiFunction, own)),
            VpiObjectOf(Named(vpiMethods, c, "m")));
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiFunction, inherited)),
            VpiObjectOf(Named(vpiMethods, b, "g")));
}

TEST_F(CallsOutsideProcedures, AClassObjsConstraintsCallIsShaped) {
  Run("module top;\n"
      "  function automatic int f(int v); return v; endfunction\n"
      "  class C; rand int x;\n"
      "    function int m(); return 1; endfunction\n"
      "    constraint c { x < f(5); x > $sf(1); x != m(); }\n"
      "  endclass\n"
      "  C h = new;\n"
      "endmodule\n");
  vpiHandle obj = vpi_handle(vpiClassObj, By("top.h"));
  ASSERT_NE(obj, nullptr);
  const std::vector<vpiHandle> kItems =
      ObjectsOf(vpiConstraintItem, Named(vpiConstraint, obj, "c"));
  ASSERT_EQ(kItems.size(), 3U);
  ExpectFunctionCall(OperandOf(kItems[0], 1), "f", obj);
  ExpectSystemCall(OperandOf(kItems[1], 1), obj);
  vpiHandle own = OperandOf(kItems[2], 1);
  ASSERT_NE(own, nullptr);
  EXPECT_EQ(vpi_get(vpiType, own), vpiMethodFuncCall);
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiPrefix, own)), VpiObjectOf(obj));
}

TEST_F(CallsOutsideProcedures, AnInheritedConstraintsCallFindsItsCallee) {
  Run("package p;\n"
      "  function automatic int g(int v); return v; endfunction\n"
      "  class B; rand int x; constraint b { x < g(1); } endclass\n"
      "endpackage\n"
      "import p::*;\n"
      "class D extends B; endclass\n"
      "module top; D h = new; endmodule\n");
  vpiHandle obj = vpi_handle(vpiClassObj, By("top.h"));
  ASSERT_NE(obj, nullptr);
  const std::vector<vpiHandle> kItems =
      ObjectsOf(vpiConstraintItem, Named(vpiConstraint, obj, "b"));
  ASSERT_EQ(kItems.size(), 1U);
  ExpectFunctionCall(OperandOf(kItems[0], 1), "g", obj);
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiFunction, OperandOf(kItems[0], 1))),
            VpiObjectOf(Named(vpiTaskFunc, By("p"), "g")));
}

TEST(DeferredCallModel, ACallNoShapeResolvesKeepsItsArguments) {
  SimFixture f;
  RtlirDesign* design = ElaborateSrc("module top; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  std::deque<VpiObject> made;
  std::deque<std::string> kept;
  const VpiAttachBuild kBuild{[&made] { return &made.emplace_back(); },
                              [&kept](std::string name) {
                                kept.push_back(std::move(name));
                                return std::string_view(kept.back());
                              },
                              f.arena};
  VpiCallSiteObjects sites;
  VpiStmtObjects stmts;
  const VpiCallObjects kObjects;
  const VpiCallBuild kCalls{
      f.ctx,
      [](std::string_view) { return VpiRegisteredSystf{}; },
      sites,
      stmts,
      kObjects.classes,
      kObjects.class_sites,
      kObjects.subroutines,
      kObjects.unit_typespecs};
  Expr argument;
  argument.kind = ExprKind::kIntegerLiteral;
  argument.text = "7";
  argument.int_val = 7;
  Expr call;
  call.kind = ExprKind::kCall;
  call.args = {&argument};
  VpiObject scope;
  scope.type = vpiModule;
  VpiObject held;
  held.type = vpiFuncCall;
  std::vector<VpiDeferredCall> deferred = {
      {&call, &held, VpiCallStand{&scope}, "top", {}}};
  VpiShapeDeferredCalls(design, {}, deferred, kCalls, kBuild);
  ASSERT_EQ(held.arguments.size(), 1U);
  EXPECT_EQ(held.arguments[0]->type, vpiConstant);
  EXPECT_EQ(held.parent, nullptr);
}

}  // namespace
}  // namespace delta
