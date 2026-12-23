#include <gtest/gtest.h>

#include <algorithm>
#include <cstdint>
#include <initializer_list>
#include <string>
#include <vector>

#include "helpers_event_callbacks.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

vpiHandle FirstStmtOf(int type, vpiHandle stmt) {
  if (stmt == nullptr) return nullptr;
  if (vpi_get(vpiType, stmt) == type) return stmt;
  if (vpiHandle found = FirstStmtOf(type, vpi_handle(vpiStmt, stmt))) {
    return found;
  }
  vpiHandle it = vpi_iterate(vpiStmt, stmt);
  if (it == nullptr) return nullptr;
  while (vpiHandle child = vpi_scan(it)) {
    if (vpiHandle found = FirstStmtOf(type, child)) {
      vpi_release_handle(it);
      return found;
    }
  }
  return nullptr;
}

vpiHandle FirstStmtOfTop(int type) {
  vpiHandle it = vpi_iterate(vpiProcess, TopObject("top"));
  if (it == nullptr) return nullptr;
  while (vpiHandle proc = vpi_scan(it)) {
    if (vpiHandle found = FirstStmtOf(type, vpi_handle(vpiStmt, proc))) {
      vpi_release_handle(it);
      return found;
    }
  }
  return nullptr;
}

TEST_F(EventCallbacksOfARun, AValueChangeOnAnEventStatementFiresAsItRuns) {
  Armer() = [] {
    PlaceEventCallback(cbValueChange, FirstStmtOfTop(vpiEventStmt));
  };
  Run("module top; timeunit 1ns; timeprecision 1ns; event ev;\n"
      "  initial begin $arm; repeat (2) begin #1 -> ev; end end\n"
      "endmodule\n");
  const std::vector<EventDelivery> kChanges = DeliveriesOf(cbValueChange);
  ASSERT_EQ(kChanges.size(), 2u);
  EXPECT_EQ(kChanges[0].obj_type, vpiEventStmt);
  EXPECT_FALSE(kChanges[0].has_value);
  EXPECT_EQ(kChanges[0].now, 1u);
  EXPECT_FALSE(kChanges[1].has_value);
  EXPECT_EQ(kChanges[1].now, 2u);
}

TEST_F(EventCallbacksOfARun, AStrengthOnlyChangeFiresOnlyAStrengthCallback) {
  Armer() = [] {
    PlaceEventCallback(cbValueChange, TopObject("top.w"), vpiStrengthVal);
    PlaceEventCallback(cbValueChange, TopObject("top.w"), vpiBinStrVal);
  };
  Run("module top; timeunit 1ns; timeprecision 1ns;\n"
      "  reg en = 1;\n"
      "  wire w;\n"
      "  assign (strong1, strong0) w = en ? 1'b1 : 1'bz;\n"
      "  assign (weak1, weak0) w = 1'b1;\n"
      "  initial $arm;\n"
      "  initial #1 en = 0;\n"
      "endmodule\n");
  int strength_calls = 0;
  int text_calls = 0;
  for (const EventDelivery& d : DeliveriesOf(cbValueChange)) {
    if (d.now != 1) continue;
    if (d.format == vpiStrengthVal) ++strength_calls;
    if (d.format == vpiBinStrVal) ++text_calls;
  }
  EXPECT_EQ(strength_calls, 1);
  EXPECT_EQ(text_calls, 0);
}

constexpr const char* kForceReleaseOfA =
    "module top; timeunit 1ns; timeprecision 1ns; logic [3:0] a = 0;\n"
    "  initial begin $arm; #1 force a = 4'd9; #1 release a; end\n"
    "endmodule\n";

TEST_F(EventCallbacksOfARun, AForceCallbackOnNoObjectIsGivenTheValue) {
  Armer() = [] {
    PlaceEventCallback(cbForce, nullptr);
    PlaceEventCallback(cbRelease, nullptr);
  };
  Run(kForceReleaseOfA);
  const std::vector<EventDelivery> kForces = DeliveriesOf(cbForce);
  ASSERT_EQ(kForces.size(), 1u);
  EXPECT_EQ(kForces[0].value, 9);
  const std::vector<EventDelivery> kReleases = DeliveriesOf(cbRelease);
  ASSERT_EQ(kReleases.size(), 1u);
  EXPECT_EQ(kReleases[0].value, 9);
  EXPECT_EQ(kReleases[0].now, 2u);
}

TEST_F(EventCallbacksOfARun, AForceCallbackOnOneVariableSkipsAnother) {
  Armer() = [] { PlaceEventCallback(cbForce, TopObject("top.b")); };
  Run("module top; timeunit 1ns; timeprecision 1ns;\n"
      "  logic [3:0] a = 0, b = 0;\n"
      "  initial begin $arm; #1 force a = 4'd9; #1 force b = 4'd5; end\n"
      "endmodule\n");
  const std::vector<EventDelivery> kForces = DeliveriesOf(cbForce);
  ASSERT_EQ(kForces.size(), 1u);
  EXPECT_EQ(kForces[0].value, 5);
  EXPECT_EQ(kForces[0].now, 2u);
}

TEST_F(EventCallbacksOfARun, AForceCallbackTakesTheValueItWasRegisteredFor) {
  Armer() = [] {
    s_cb_data data = {};
    data.reason = cbForce;
    data.cb_rtn = &RecordEventDelivery;
    ASSERT_NE(vpi_register_cb(&data), nullptr);
    data.cb_rtn = nullptr;
    ASSERT_NE(vpi_register_cb(&data), nullptr);
    PlaceEventCallback(cbForce, nullptr, vpiSuppressVal);
  };
  Run(kForceReleaseOfA);
  const std::vector<EventDelivery> kForces = DeliveriesOf(cbForce);
  ASSERT_EQ(kForces.size(), 2u);
  EXPECT_FALSE(kForces[0].has_value);
  EXPECT_TRUE(kForces[1].has_value);
  EXPECT_EQ(kForces[1].format, vpiSuppressVal);
  EXPECT_EQ(kForces[1].value, 0);
}

TEST_F(EventCallbacksOfARun, AssignAndDeassignCallbacksFire) {
  Armer() = [] {
    PlaceEventCallback(cbAssign, TopObject("top.q"));
    PlaceEventCallback(cbDeassign, TopObject("top.q"));
  };
  Run("module top; timeunit 1ns; timeprecision 1ns; reg q;\n"
      "  initial begin $arm; #1 assign q = 1'b1; #1 deassign q; end\n"
      "endmodule\n");
  const std::vector<EventDelivery> kAssigns = DeliveriesOf(cbAssign);
  ASSERT_EQ(kAssigns.size(), 1u);
  EXPECT_EQ(kAssigns[0].obj_type, vpiAssignStmt);
  EXPECT_EQ(kAssigns[0].value, 1);
  EXPECT_EQ(kAssigns[0].now, 1u);
  const std::vector<EventDelivery> kDeassigns = DeliveriesOf(cbDeassign);
  ASSERT_EQ(kDeassigns.size(), 1u);
  EXPECT_EQ(kDeassigns[0].obj_type, vpiDeassign);
  EXPECT_EQ(kDeassigns[0].value, 1);
  EXPECT_EQ(kDeassigns[0].now, 2u);
}

void PlaceDisableOn(std::initializer_list<const char*> names) {
  for (const char* name : names) {
    vpiHandle scope = TopObject(name);
    EXPECT_NE(scope, nullptr) << name;
    PlaceEventCallback(cbDisable, scope);
  }
}

TEST_F(EventCallbacksOfARun, ADisableCallbackNamesEachDisabledBlock) {
  Armer() = [] { PlaceDisableOn({"top.a.blk", "top.b.blk", "top.f"}); };
  Run("module child; timeunit 1ns; timeprecision 1ns;\n"
      "  initial begin : blk #2 $display(\"blk ran on\"); end\n"
      "  initial #1 disable blk;\n"
      "endmodule\n"
      "module top; timeunit 1ns; timeprecision 1ns;\n"
      "  child a(); child b();\n"
      "  initial $arm;\n"
      "  initial fork : f #2 $display(\"f ran on\"); join\n"
      "  initial #1 disable f;\n"
      "endmodule\n");
  std::vector<int> kinds;
  for (const EventDelivery& d : DeliveriesOf(cbDisable)) {
    EXPECT_EQ(d.now, 1u);
    EXPECT_EQ(d.obj, d.obj_type == vpiNamedFork ? "f" : "blk");
    kinds.push_back(d.obj_type);
  }
  std::ranges::sort(kinds);
  EXPECT_EQ(kinds,
            (std::vector<int>{vpiNamedBegin, vpiNamedBegin, vpiNamedFork}));
}

TEST_F(EventCallbacksOfARun, ADisableCallbackIsCalledForTheScopeItNames) {
  Armer() = [] {
    PlaceDisableOn({"top.t", "top.lbl", "top.b.inner", "top.c.blk"});
  };
  Run("module child; timeunit 1ns; timeprecision 1ns;\n"
      "  initial begin : blk #9 $display(\"blk ran on\"); end\n"
      "endmodule\n"
      "module top; timeunit 1ns; timeprecision 1ns;\n"
      "  child c();\n"
      "  task t; #9 $display(\"t ran on\"); endtask\n"
      "  initial $arm;\n"
      "  initial t;\n"
      "  initial begin lbl: #9 $display(\"lbl ran on\"); end\n"
      "  initial begin : a begin : inner #9 $display(\"a ran on\"); end end\n"
      "  initial begin : b begin : inner #9 $display(\"b ran on\"); end end\n"
      "  initial begin\n"
      "    #1 disable t; #1 disable lbl; #1 disable a.inner;\n"
      "    #1 disable b.inner; #1 disable c.blk;\n"
      "  end\n"
      "endmodule\n");
  std::vector<std::string> names;
  std::vector<uint32_t> times;
  for (const EventDelivery& d : DeliveriesOf(cbDisable)) {
    names.push_back(d.obj);
    times.push_back(d.now);
  }
  EXPECT_EQ(names, (std::vector<std::string>{"t", "lbl", "inner", "blk"}));
  EXPECT_EQ(times, (std::vector<uint32_t>{1, 2, 4, 5}));
}

TEST_F(EventCallbacksOfARun, ADisableCallbackNeedsASystemCallInTheBlock) {
  Armer() = [] { PlaceDisableOn({"top.plain", "top.calls"}); };
  Run("module top; timeunit 1ns; timeprecision 1ns; int x;\n"
      "  initial $arm;\n"
      "  initial begin : plain #9 x = 1; end\n"
      "  initial begin : calls #9 x = $urandom; end\n"
      "  initial begin #1 disable plain; #1 disable calls; end\n"
      "endmodule\n");
  const std::vector<EventDelivery> kDisables = DeliveriesOf(cbDisable);
  ASSERT_EQ(kDisables.size(), 1u);
  EXPECT_EQ(kDisables[0].obj, "calls");
  EXPECT_EQ(kDisables[0].now, 2u);
}

TEST_F(EventCallbacksOfARun, ADisableCallbackOnASystemCallFiresWithItsBlock) {
  Armer() = [] {
    PlaceEventCallback(cbDisable,
                       FirstStmtOf(vpiSysTaskCall, TopObject("top.outer")));
    PlaceEventCallback(cbDisable,
                       FirstStmtOf(vpiSysTaskCall, TopObject("top.other")));
  };
  Run("module top; timeunit 1ns; timeprecision 1ns;\n"
      "  initial $arm;\n"
      "  initial begin : outer\n"
      "    begin : inner #9 $display(\"outer ran on\"); end\n"
      "  end\n"
      "  initial begin : other #9 $display(\"other ran on\"); end\n"
      "  initial #1 disable outer;\n"
      "endmodule\n");
  const std::vector<EventDelivery> kDisables = DeliveriesOf(cbDisable);
  ASSERT_EQ(kDisables.size(), 1u);
  EXPECT_EQ(kDisables[0].obj_type, vpiSysTaskCall);
  EXPECT_EQ(kDisables[0].now, 1u);
}

TEST_F(EventCallbacksOfARun, ADisableCallbackFiresForAFunctionsBlock) {
  Armer() = [] { PlaceDisableOn({"top.f.body"}); };
  Run("module top; timeunit 1ns; timeprecision 1ns;\n"
      "  function int f(int n);\n"
      "    begin : body\n"
      "      if (n > 0) disable body;\n"
      "      $display(\"body ran on\");\n"
      "    end\n"
      "    return n;\n"
      "  endfunction\n"
      "  int r;\n"
      "  initial begin $arm; #1 r = f(1); end\n"
      "endmodule\n");
  const std::vector<EventDelivery> kDisables = DeliveriesOf(cbDisable);
  ASSERT_EQ(kDisables.size(), 1u);
  EXPECT_EQ(kDisables[0].obj, "body");
  EXPECT_EQ(kDisables[0].obj_type, vpiNamedBegin);
  EXPECT_EQ(kDisables[0].now, 1u);
}

TEST_F(EventCallbacksOfARun, AnEnterThreadCallbackFiresOnEachResume) {
  Armer() = [] { PlaceEventCallback(cbEnterThread, nullptr); };
  Run("module top; timeunit 1ns; timeprecision 1ns;\n"
      "  initial begin $arm; #1; #1; end\n"
      "endmodule\n");
  const std::vector<EventDelivery> kEntries = DeliveriesOf(cbEnterThread);
  ASSERT_EQ(kEntries.size(), 2u);
  EXPECT_EQ(kEntries[0].obj_type, vpiThread);
  EXPECT_EQ(kEntries[0].now, 1u);
  EXPECT_EQ(kEntries[1].obj_type, vpiThread);
  EXPECT_EQ(kEntries[1].now, 2u);
}

std::vector<uint32_t> ResumeTimes() {
  std::vector<uint32_t> times;
  for (const EventDelivery& d : DeliveriesOf(cbEnterThread)) {
    times.push_back(d.now);
  }
  return times;
}

TEST_F(EventCallbacksOfARun, AnEvaluatedEventExpressionEntersNoThread) {
  Armer() = [] { PlaceEventCallback(cbEnterThread, nullptr); };
  Run("module top; timeunit 1ns; timeprecision 1ns;\n"
      "  logic a = 0, b = 0;\n"
      "  initial $arm;\n"
      "  initial @(a & b);\n"
      "  initial begin #1 a = 1; #1 a = 0; end\n"
      "endmodule\n");
  EXPECT_EQ(ResumeTimes(), (std::vector<uint32_t>{1, 2}));
}

TEST_F(EventCallbacksOfARun, AnEventExpressionThatChangesEntersItsThreadOnce) {
  Armer() = [] { PlaceEventCallback(cbEnterThread, nullptr); };
  Run("module top; timeunit 1ns; timeprecision 1ns;\n"
      "  logic a = 0, b = 0;\n"
      "  initial $arm;\n"
      "  initial @(a ^ b);\n"
      "  initial #1 a = 1;\n"
      "endmodule\n");
  EXPECT_EQ(ResumeTimes(), (std::vector<uint32_t>{1, 1}));
}

TEST_F(EventCallbacksOfARun, AnEvaluatedConditionEntersNoThread) {
  Armer() = [] { PlaceEventCallback(cbEnterThread, nullptr); };
  Run("module top; timeunit 1ns; timeprecision 1ns;\n"
      "  logic a = 0, b = 0, on = 1, off = 0;\n"
      "  initial $arm;\n"
      "  initial @(a iff on);\n"
      "  initial @(b iff off);\n"
      "  initial begin #1 a = 1; b = 1; end\n"
      "endmodule\n");
  EXPECT_EQ(ResumeTimes(), (std::vector<uint32_t>{1, 1}));
}

TEST_F(EventCallbacksOfARun, AThreadThatWakesAnotherIsNotEnteredAgain) {
  Armer() = [] { PlaceEventCallback(cbEnterThread, nullptr); };
  Run("module top; timeunit 1ns; timeprecision 1ns;\n"
      "  logic a = 0, b = 0, c = 0;\n"
      "  event ev;\n"
      "  initial $arm;\n"
      "  initial @(posedge a);\n"
      "  initial @(posedge b);\n"
      "  initial wait (c);\n"
      "  initial @ev;\n"
      "  initial begin #1 a = 1; b <= 1; c = 1; -> ev; #1; end\n"
      "endmodule\n");
  EXPECT_EQ(ResumeTimes(), (std::vector<uint32_t>{1, 1, 1, 1, 1, 2}));
}

TEST_F(EventCallbacksOfARun, AMonitorOrStrobeDisplayEntersNoThread) {
  Armer() = [] { PlaceEventCallback(cbEnterThread, nullptr); };
  Run("module top; timeunit 1ns; timeprecision 1ns;\n"
      "  int v;\n"
      "  initial $arm;\n"
      "  initial begin\n"
      "    $monitor(\"%0d\", v);\n"
      "    #1 v = 1; $strobe(\"%0d\", v);\n"
      "    #1 v = 2;\n"
      "  end\n"
      "endmodule\n");
  EXPECT_EQ(ResumeTimes(), (std::vector<uint32_t>{1, 2}));
}

TEST_F(EventCallbacksOfARun, AStrengthChangeReachesOnlyItsOwnStrengthCallback) {
  Armer() = [] {
    PlaceEventCallback(cbValueChange, TopObject("top.w"), vpiStrengthVal);
    PlaceEventCallback(cbValueChange, TopObject("top.v"), vpiStrengthVal);
    PlaceEventCallback(cbForce, TopObject("top.w"));
    static s_vpi_value strength = {};
    strength.format = vpiStrengthVal;
    s_cb_data without_routine = {};
    without_routine.reason = cbValueChange;
    without_routine.obj = TopObject("top.w");
    without_routine.value = &strength;
    ASSERT_NE(vpi_register_cb(&without_routine), nullptr);
    s_cb_data without_value = {};
    without_value.reason = cbValueChange;
    without_value.cb_rtn = &RecordEventDelivery;
    without_value.obj = TopObject("top.w");
    ASSERT_NE(vpi_register_cb(&without_value), nullptr);
  };
  Run("module top; timeunit 1ns; timeprecision 1ns;\n"
      "  reg en = 1;\n"
      "  wire w, v;\n"
      "  assign (strong1, strong0) w = en ? 1'b1 : 1'bz;\n"
      "  assign (weak1, weak0) w = 1'b1;\n"
      "  assign v = 1'b1;\n"
      "  initial $arm;\n"
      "  initial #1 en = 0;\n"
      "endmodule\n");
  std::vector<EventDelivery> weakened;
  for (const EventDelivery& d : EventDeliveries()) {
    if (d.now == 1) weakened.push_back(d);
  }
  ASSERT_EQ(weakened.size(), 1u);
  EXPECT_EQ(weakened[0].reason, cbValueChange);
  EXPECT_EQ(weakened[0].obj, "w");
  EXPECT_EQ(weakened[0].format, vpiStrengthVal);
}

TEST_F(EventCallbacksOfARun, ASuppressedValueIsNotReadForTheCallback) {
  Armer() = [] {
    PlaceEventCallback(cbValueChange, TopObject("top.a"), vpiSuppressVal);
  };
  Run("module top; timeunit 1ns; timeprecision 1ns; int a;\n"
      "  initial begin $arm; #1 a = 5; end\n"
      "endmodule\n");
  const std::vector<EventDelivery> kChanges = DeliveriesOf(cbValueChange);
  ASSERT_EQ(kChanges.size(), 1u);
  EXPECT_EQ(kChanges[0].now, 1u);
  EXPECT_EQ(kChanges[0].format, vpiSuppressVal);
  EXPECT_EQ(kChanges[0].value, 0);
}

}  // namespace
}  // namespace delta
