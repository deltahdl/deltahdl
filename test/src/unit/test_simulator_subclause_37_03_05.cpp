#include <gtest/gtest.h>

#include <string_view>
#include <vector>

#include "fixture_simulator.h"
#include "fixture_vpi_run.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_model_helpers1.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class ExpressionsWithSideEffects : public ::testing::Test {
 protected:
  VpiContext ctx_;
  VpiContextInstallation installed_{ctx_};
};

TEST_F(ExpressionsWithSideEffects, GetValueEvaluatesTheSideEffect) {
  VpiObject call;
  call.type = vpiFuncCall;
  call.has_side_effects = true;

  s_vpi_value value = {};
  value.format = vpiIntVal;

  vpi_get_value(VpiHandleOf(&call), &value);
  EXPECT_EQ(call.side_effect_count, 1);

  vpi_get_value(VpiHandleOf(&call), &value);
  EXPECT_EQ(call.side_effect_count, 2);
}

TEST_F(ExpressionsWithSideEffects,
       GetValueOnPlainExpressionEvaluatesNoSideEffect) {
  VpiObject expr;
  expr.type = vpiOperation;

  s_vpi_value value = {};
  value.format = vpiIntVal;

  vpi_get_value(VpiHandleOf(&expr), &value);
  EXPECT_EQ(expr.side_effect_count, 0);
  EXPECT_FALSE(VpiExpressionHasSideEffects(&expr));
}

TEST_F(ExpressionsWithSideEffects, GetPropertyNeedingSideEffectEvalIsAnError) {
  VpiObject call;
  call.type = vpiFuncCall;
  call.property_needs_side_effect_eval = true;

  EXPECT_EQ(vpi_get(vpiSize, VpiHandleOf(&call)), vpiUndefined);

  s_vpi_error_info info = {};
  EXPECT_EQ(vpi_chk_error(&info), vpiError);
  EXPECT_EQ(call.side_effect_count, 0);
}

TEST_F(ExpressionsWithSideEffects, GetTypeIsAllowedOnSuchAnExpression) {
  VpiObject call;
  call.type = vpiFuncCall;
  call.property_needs_side_effect_eval = true;

  EXPECT_EQ(vpi_get(vpiType, VpiHandleOf(&call)), vpiFuncCall);

  s_vpi_error_info info = {};
  EXPECT_EQ(vpi_chk_error(&info), 0);
}

TEST_F(ExpressionsWithSideEffects,
       HandleRelationNeedingSideEffectEvalIsAnError) {
  VpiObject call;
  call.type = vpiFuncCall;
  call.property_needs_side_effect_eval = true;

  EXPECT_EQ(vpi_handle(vpiExpr, VpiHandleOf(&call)), nullptr);

  s_vpi_error_info info = {};
  EXPECT_EQ(vpi_chk_error(&info), vpiError);
}

TEST_F(ExpressionsWithSideEffects, PutValueWithSideEffectingIndexIsAnError) {
  VpiObject post_inc;
  post_inc.type = vpiOperation;
  post_inc.has_side_effects = true;

  VpiObject select;
  select.type = vpiReg;
  select.index_expressions.push_back(&post_inc);

  s_vpi_value value = {};
  value.format = vpiIntVal;
  value.value.integer = 1;

  EXPECT_EQ(vpi_put_value(VpiHandleOf(&select), &value, nullptr, vpiNoDelay),
            nullptr);

  s_vpi_error_info info = {};
  EXPECT_EQ(vpi_chk_error(&info), vpiError);
  EXPECT_EQ(post_inc.side_effect_count, 0);
}

TEST_F(ExpressionsWithSideEffects,
       PutValueWithLaterSideEffectingIndexIsAnError) {
  VpiObject leading;
  leading.type = vpiConstant;

  VpiObject pre_dec;
  pre_dec.type = vpiOperation;
  pre_dec.has_side_effects = true;

  VpiObject select;
  select.type = vpiReg;
  select.index_expressions.push_back(&leading);
  select.index_expressions.push_back(&pre_dec);

  s_vpi_value value = {};
  value.format = vpiIntVal;
  value.value.integer = 1;

  EXPECT_EQ(vpi_put_value(VpiHandleOf(&select), &value, nullptr, vpiNoDelay),
            nullptr);

  s_vpi_error_info info = {};
  EXPECT_EQ(vpi_chk_error(&info), vpiError);
  EXPECT_EQ(pre_dec.side_effect_count, 0);
}

TEST_F(ExpressionsWithSideEffects, PutValueWithPlainIndexIsNotRefused) {
  VpiObject constant;
  constant.type = vpiConstant;

  VpiObject select;
  select.type = vpiReg;
  select.index_expressions.push_back(&constant);

  s_vpi_value value = {};
  value.format = vpiIntVal;
  value.value.integer = 1;

  vpi_put_value(VpiHandleOf(&select), &value, nullptr, vpiNoDelay);

  s_vpi_error_info info = {};
  EXPECT_EQ(vpi_chk_error(&info), 0);
}

TEST(SideEffectClassification, TheFormsTheSubclauseLists) {
  SimFixture f;

  EXPECT_TRUE(VpiSourceExprHasSideEffects(ParseExprFrom("i++", f)));
  EXPECT_TRUE(VpiSourceExprHasSideEffects(ParseExprFrom("--i", f)));
  EXPECT_TRUE(VpiSourceExprHasSideEffects(ParseExprFrom("(j = 3)", f)));
  EXPECT_TRUE(VpiSourceExprHasSideEffects(ParseExprFrom("(j += 3)", f)));

  EXPECT_TRUE(VpiSourceExprHasSideEffects(ParseExprFrom("a + (i++)", f)));
  EXPECT_TRUE(VpiSourceExprHasSideEffects(ParseExprFrom("my_array[i++]", f)));

  EXPECT_FALSE(VpiSourceExprHasSideEffects(ParseExprFrom("a + b", f)));
  EXPECT_FALSE(VpiSourceExprHasSideEffects(ParseExprFrom("my_array[k]", f)));
  EXPECT_FALSE(VpiSourceExprHasSideEffects(nullptr));
}

TEST(SideEffectClassification, EveryIncrementDecrementAndAssignmentOperator) {
  SimFixture f;
  for (const char* expr :
       {"++i", "i--", "(j -= 3)", "(j *= 3)", "(j /= 3)", "(j %= 3)",
        "(j &= 3)", "(j |= 3)", "(j ^= 3)", "(j <<= 3)", "(j >>= 3)",
        "(j <<<= 3)", "(j >>>= 3)"}) {
    EXPECT_TRUE(VpiSourceExprHasSideEffects(ParseExprFrom(expr, f))) << expr;
  }
}

TEST(SideEffectClassification, AnArgumentOrElementCarriesItsSideEffects) {
  SimFixture f;
  EXPECT_TRUE(VpiSourceExprHasSideEffects(ParseExprFrom("f(i++)", f)));
  EXPECT_TRUE(VpiSourceExprHasSideEffects(ParseExprFrom("{a, i++}", f)));
  EXPECT_TRUE(
      VpiSourceExprHasSideEffects(ParseExprFrom("'{0: i++, default: b}", f)));
  EXPECT_FALSE(VpiSourceExprHasSideEffects(ParseExprFrom("{a, b}", f)));
  EXPECT_FALSE(
      VpiSourceExprHasSideEffects(ParseExprFrom("'{0: a, default: b}", f)));
}

bool g_arg_has_side_effects = false;
int g_arg_side_effect_count = -1;

PLI_INT32 ProbeArgumentCalltf(PLI_BYTE8*) {
  vpiHandle call = vpi_handle(vpiSysTfCall, nullptr);
  if (call == nullptr) return 0;
  vpiHandle itr = vpi_iterate(vpiArgument, call);
  if (itr == nullptr) return 0;
  vpiHandle arg = vpi_scan(itr);
  if (arg == nullptr) return 0;

  g_arg_has_side_effects = VpiExpressionHasSideEffects(VpiObjectOf(arg));
  s_vpi_value value = {};
  value.format = vpiIntVal;
  vpi_get_value(arg, &value);
  g_arg_side_effect_count = VpiObjectOf(arg)->side_effect_count;
  return 0;
}

TEST(SideEffectClassification, ASystemTaskArgumentCarriesItsSideEffects) {
  VpiContext vpi_ctx;
  const VpiContextInstallation kInstalled(vpi_ctx);
  g_arg_has_side_effects = false;
  g_arg_side_effect_count = -1;

  s_vpi_systf_data data = {};
  data.type = vpiSysTask;
  data.tfname = VpiText("$probe");
  data.calltf = &ProbeArgumentCalltf;
  ASSERT_NE(vpi_register_systf(&data), nullptr);

  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  integer i;\n"
      "  initial begin\n"
      "    i = 0;\n"
      "    $probe(i++);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);

  EXPECT_TRUE(g_arg_has_side_effects);
  EXPECT_EQ(g_arg_side_effect_count, 1);
}

bool RefusedForASideEffectingIndex() {
  s_vpi_error_info info = {};
  if (vpi_chk_error(&info) == 0 || info.message == nullptr) return false;
  return std::string_view(info.message)
             .find(
                 "index expression with side "
                 "effects") != std::string_view::npos;
}

void PutThree(vpiHandle obj) {
  s_vpi_value value = {};
  value.format = vpiIntVal;
  value.value.integer = 3;
  vpi_put_value(obj, &value, nullptr, vpiNoDelay);
}

std::vector<bool> g_args_refused;

PLI_INT32 PutEachArgumentCalltf(PLI_BYTE8*) {
  vpiHandle call = vpi_handle(vpiSysTfCall, nullptr);
  vpiHandle itr = call == nullptr ? nullptr : vpi_iterate(vpiArgument, call);
  if (itr == nullptr) return 0;
  while (vpiHandle arg = vpi_scan(itr)) {
    if (vpi_get(vpiOpType, arg) == vpiNullOp) {
      g_args_refused.push_back(false);
      continue;
    }
    PutThree(arg);
    g_args_refused.push_back(RefusedForASideEffectingIndex());
  }
  return 0;
}

std::vector<bool> ArgumentsRefusingAPut(const char* src) {
  VpiContext vpi_ctx;
  const VpiContextInstallation kInstalled(vpi_ctx);
  g_args_refused.clear();

  s_vpi_systf_data data = {};
  data.type = vpiSysTask;
  data.tfname = VpiText("$put_each");
  data.calltf = &PutEachArgumentCalltf;
  EXPECT_NE(vpi_register_systf(&data), nullptr);

  SimFixture f;
  RtlirDesign* design = ElaborateSrc(src, f);
  EXPECT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  if (design != nullptr) LowerAndRun(design, f);
  return g_args_refused;
}

TEST(SideEffectingIndexDesign,
     APutThroughAnArgumentsSideEffectingIndexIsRefused) {
  EXPECT_EQ(ArgumentsRefusingAPut("module t;\n"
                                  "  integer i;\n"
                                  "  int a[4];\n"
                                  "  bit [3:0] b[4];\n"
                                  "  initial begin\n"
                                  "    i = 1;\n"
                                  "    $put_each(a[i++], , b[i--][1], a[i]);\n"
                                  "  end\n"
                                  "endmodule\n"),
            (std::vector<bool>{true, false, true, false}));
}

TEST(SideEffectingIndexDesign, APutThroughAFunctionThatChangesStateIsRefused) {
  EXPECT_EQ(ArgumentsRefusingAPut(
                "module top;\n"
                "  int a[8];\n"
                "  int count;\n"
                "  function automatic int bump();\n"
                "    count++;\n"
                "    return count;\n"
                "  endfunction\n"
                "  function automatic int ticket();\n"
                "    static int last = 0;\n"
                "    last++;\n"
                "    return last;\n"
                "  endfunction\n"
                "  function automatic int relay();\n"
                "    return bump();\n"
                "  endfunction\n"
                "  function automatic int twice(int x);\n"
                "    return 2 * x;\n"
                "  endfunction\n"
                "  function automatic int through_a_local(int x);\n"
                "    int sum;\n"
                "    sum = x;\n"
                "    sum++;\n"
                "    return sum;\n"
                "  endfunction\n"
                "  initial $put_each(a[bump()], a[ticket()], a[relay()],\n"
                "                    a[twice(1)], a[through_a_local(1)]);\n"
                "endmodule\n"),
            (std::vector<bool>{true, true, true, false, false}));
}

TEST(SideEffectingIndexDesign, APutThroughAMethodThatChangesItsQueueIsRefused) {
  EXPECT_EQ(ArgumentsRefusingAPut(
                "module top;\n"
                "  int a[8];\n"
                "  int q[$] = '{1, 2, 3};\n"
                "  initial $put_each(a[q.pop_front()], a[q.size()]);\n"
                "endmodule\n"),
            (std::vector<bool>{true, false}));
}

TEST(SideEffectingIndexDesign,
     APutThroughAStandardMethodThatChangesStateIsRefused) {
  EXPECT_EQ(ArgumentsRefusingAPut(
                "module top;\n"
                "  int a[8];\n"
                "  int r;\n"
                "  mailbox #(int) m = new();\n"
                "  semaphore s = new(3);\n"
                "  initial $put_each(a[m.try_put(1)], a[s.try_get(1)],\n"
                "                    a[std::randomize(r)], a[m.num()]);\n"
                "endmodule\n"),
            (std::vector<bool>{true, true, true, false}));
}

TEST(SideEffectingIndexDesign,
     APutThroughASystemFunctionThatChangesStateIsRefused) {
  EXPECT_EQ(ArgumentsRefusingAPut(
                "module top;\n"
                "  int a[8];\n"
                "  int seed = 1;\n"
                "  bit [2:0] three;\n"
                "  initial $put_each(a[$dist_uniform(seed, 0, 7)],\n"
                "                    a[$bits(three)], a[$clog2(8)]);\n"
                "endmodule\n"),
            (std::vector<bool>{true, false, false}));
}

TEST(SideEffectingIndexDesign,
     APutThroughAFunctionThatDrawsARandomNumberIsRefused) {
  EXPECT_EQ(ArgumentsRefusingAPut(
                "module top;\n"
                "  int a[8];\n"
                "  initial $put_each(a[$urandom()], a[$urandom_range(7)],\n"
                "                    a[$random()], a[$clog2(8)]);\n"
                "endmodule\n"),
            (std::vector<bool>{true, true, true, false}));
}

TEST(StateChangingFunction, EveryWriteToAVariableOfTheModuleCounts) {
  EXPECT_EQ(
      ArgumentsRefusingAPut(
          "module top;\n"
          "  int a[8];\n"
          "  int count = 5;\n"
          "  bit [7:0] word;\n"
          "  bit [3:0] high, low;\n"
          "  struct { int f; } rec;\n"
          "  int q[$] = '{1, 2, 3};\n"
          "  int seed = 1;\n"
          "  function automatic int decrement();\n"
          "    count--;\n"
          "    return 1;\n"
          "  endfunction\n"
          "  function automatic int compound();\n"
          "    count += 2;\n"
          "    return 1;\n"
          "  endfunction\n"
          "  function automatic int in_an_expression();\n"
          "    int n;\n"
          "    n = 1 + (count = 3);\n"
          "    return n;\n"
          "  endfunction\n"
          "  function automatic int one_bit();\n"
          "    word[1] = ~word[1];\n"
          "    return 1;\n"
          "  endfunction\n"
          "  function automatic int one_member();\n"
          "    rec.f = rec.f + 1;\n"
          "    return 1;\n"
          "  endfunction\n"
          "  function automatic int through_a_concatenation();\n"
          "    {high, low} = word + 8'd1;\n"
          "    return 1;\n"
          "  endfunction\n"
          "  function automatic int from_a_queue();\n"
          "    return q.pop_front();\n"
          "  endfunction\n"
          "  function automatic int from_a_seed();\n"
          "    return $dist_uniform(seed, 0, 7);\n"
          "  endfunction\n"
          "  initial $put_each(a[decrement()], a[compound()], "
          "a[in_an_expression()],\n"
          "                    a[one_bit()], a[one_member()], "
          "a[through_a_concatenation()],\n"
          "                    a[from_a_queue()], a[from_a_seed()]);\n"
          "endmodule\n"),
      (std::vector<bool>{true, true, true, true, true, true, true, true}));
}

TEST(StateChangingFunction, AWriteToItsOwnVariablesDoesNotCount) {
  EXPECT_EQ(
      ArgumentsRefusingAPut(
          "module top;\n"
          "  int a[8];\n"
          "  int count = 5;\n"
          "  function automatic int loops();\n"
          "    int n;\n"
          "    n = 0;\n"
          "    for (int i = 0; i < 3; i++) n += i;\n"
          "    foreach (a[k]) n--;\n"
          "    return n + 6;\n"
          "  endfunction\n"
          "  function automatic int hides_the_modules_variable(int x);\n"
          "    int count;\n"
          "    count = x;\n"
          "    count++;\n"
          "    return count;\n"
          "  endfunction\n"
          "  function automatic int from_its_own_queue(int x);\n"
          "    int own[$];\n"
          "    own.push_back(x);\n"
          "    return own.pop_front();\n"
          "  endfunction\n"
          "  function automatic int from_its_own_seed(int s);\n"
          "    return $dist_uniform(s, 0, 7);\n"
          "  endfunction\n"
          "  initial $put_each(a[loops()], a[hides_the_modules_variable(2)],\n"
          "                    a[from_its_own_queue(3)], "
          "a[from_its_own_seed(1)]);\n"
          "endmodule\n"),
      (std::vector<bool>{false, false, false, false}));
}

TEST(StateChangingFunction, ItIsFoundWhereverItIsDeclared) {
  EXPECT_EQ(ArgumentsRefusingAPut(
                "package pkg;\n"
                "  int issued;\n"
                "  function automatic int issue();\n"
                "    issued++;\n"
                "    return issued;\n"
                "  endfunction\n"
                "  function automatic int half(int x);\n"
                "    return x / 2;\n"
                "  endfunction\n"
                "endpackage\n"
                "class counter;\n"
                "  static int made;\n"
                "  int steps;\n"
                "  static function int make();\n"
                "    made++;\n"
                "    return made;\n"
                "  endfunction\n"
                "  function int step();\n"
                "    steps++;\n"
                "    return steps;\n"
                "  endfunction\n"
                "  function int peek();\n"
                "    return steps;\n"
                "  endfunction\n"
                "endclass\n"
                "module top;\n"
                "  import pkg::issue;\n"
                "  int a[8];\n"
                "  counter c = new;\n"
                "  if (1) begin : g\n"
                "    int kept;\n"
                "    function automatic int keep();\n"
                "      kept++;\n"
                "      return kept;\n"
                "    endfunction\n"
                "  end\n"
                "  initial $put_each(a[issue()], a[counter::make()], "
                "a[c.step()], a[g.keep()],\n"
                "                    a[pkg::half(4)], a[c.peek()]);\n"
                "endmodule\n"),
            (std::vector<bool>{true, true, true, true, false, false}));
}

TEST(StateChangingFunction, ARandomizeCallCountsWhenItIsGivenVariables) {
  EXPECT_EQ(ArgumentsRefusingAPut(
                "class item;\n"
                "  rand bit [1:0] x;\n"
                "  bit [1:0] y;\n"
                "endclass\n"
                "module top;\n"
                "  int a[8];\n"
                "  int count = 5;\n"
                "  item o = new;\n"
                "  initial $put_each(a[std::randomize()],\n"
                "                    a[std::randomize() with { count > 0; }],\n"
                "                    a[o.randomize(null)], a[o.randomize(x)],\n"
                "                    a[std::randomize(count)]);\n"
                "endmodule\n"),
            (std::vector<bool>{false, false, false, true, true}));
}

TEST(StateChangingFunction, EveryScopeAndEveryFormOfAssignmentIsLookedAt) {
  EXPECT_EQ(
      ArgumentsRefusingAPut("int issued;\n"
                            "function automatic int of_the_unit();\n"
                            "  issued++;\n"
                            "  return issued;\n"
                            "endfunction\n"
                            "class outer;\n"
                            "  class inner;\n"
                            "    static int made;\n"
                            "    static function int make();\n"
                            "      made++;\n"
                            "      return made;\n"
                            "    endfunction\n"
                            "    static function int count();\n"
                            "      return made;\n"
                            "    endfunction\n"
                            "  endclass\n"
                            "endclass\n"
                            "module top;\n"
                            "  parameter int P = 1;\n"
                            "  int a[8];\n"
                            "  int i;\n"
                            "  if (P == 0) begin : g\n"
                            "    int unused;\n"
                            "  end else begin : h\n"
                            "    int kept;\n"
                            "    function automatic int keep();\n"
                            "      kept++;\n"
                            "      return kept;\n"
                            "    endfunction\n"
                            "  end\n"
                            "  case (P)\n"
                            "    1: begin : c\n"
                            "      int held;\n"
                            "      function automatic int hold();\n"
                            "        held++;\n"
                            "        return held;\n"
                            "      endfunction\n"
                            "    end\n"
                            "  endcase\n"
                            "  function automatic int remembers();\n"
                            "    static int calls;\n"
                            "    calls++;\n"
                            "    return calls;\n"
                            "  endfunction\n"
                            "  function automatic int loops();\n"
                            "    for (i = 0; i < 3; i++) begin\n"
                            "    end\n"
                            "    return 1;\n"
                            "  endfunction\n"
                            "  function automatic int later();\n"
                            "    if (a[0] == 0) i <= 3;\n"
                            "    return 1;\n"
                            "  endfunction\n"
                            "  initial $put_each(a[of_the_unit()], "
                            "a[outer::inner::make()], a[h.keep()],\n"
                            "                    a[c.hold()], a[remembers()], "
                            "a[loops()], a[later()],\n"
                            "                    a[outer::inner::count()]);\n"
                            "endmodule\n"),
      (std::vector<bool>{true, true, true, true, true, true, true, false}));
}

TEST(StateChangingFunction, TheCallsOfATaskAreLookedAt) {
  EXPECT_EQ(
      ArgumentsRefusingAPut("module top;\n"
                            "  class tally;\n"
                            "    static int made;\n"
                            "    static function int make();\n"
                            "      made++;\n"
                            "      return made;\n"
                            "    endfunction\n"
                            "  endclass\n"
                            "  int a[8];\n"
                            "  int count = 5;\n"
                            "  string name = \"abc\";\n"
                            "  function automatic int bump();\n"
                            "    count++;\n"
                            "    return count;\n"
                            "  endfunction\n"
                            "  function automatic int writes_and_calls();\n"
                            "    count = 0;\n"
                            "    return bump();\n"
                            "  endfunction\n"
                            "  function automatic int spells();\n"
                            "    name.putc(0, \"x\");\n"
                            "    return 1;\n"
                            "  endfunction\n"
                            "  function automatic int spells_its_own();\n"
                            "    string own;\n"
                            "    own = \"abc\";\n"
                            "    own.putc(0, \"x\");\n"
                            "    return 1;\n"
                            "  endfunction\n"
                            "  function void scratch();\n"
                            "    automatic int n = 1;\n"
                            "    n++;\n"
                            "  endfunction\n"
                            "  function automatic int calls_scratch();\n"
                            "    scratch();\n"
                            "    return 1;\n"
                            "  endfunction\n"
                            "  task automatic put_all();\n"
                            "    $put_each(a[randomize(count)], "
                            "a[tally::make()], a[writes_and_calls()],\n"
                            "              a[spells()], a[spells_its_own()], "
                            "a[calls_scratch()]);\n"
                            "  endtask\n"
                            "  initial put_all();\n"
                            "endmodule\n"),
      (std::vector<bool>{true, true, true, true, false, false}));
}

class SideEffectingIndexOfARun : public VpiDesignRun {
 protected:
  static vpiHandle RhsOfProcess(vpiHandle scope, int n) {
    vpiHandle it = vpi_iterate(vpiProcess, scope);
    vpiHandle proc = it == nullptr ? nullptr : vpi_scan(it);
    for (int i = 0; i < n && proc != nullptr; ++i) proc = vpi_scan(it);
    if (proc == nullptr) return nullptr;
    return vpi_handle(vpiRhs, vpi_handle(vpiStmt, proc));
  }

  static vpiHandle OutsideOfTheOnlyPort(vpiHandle instance) {
    vpiHandle it = vpi_iterate(vpiPort, instance);
    return it == nullptr ? nullptr : vpi_handle(vpiHighConn, vpi_scan(it));
  }
};

TEST_F(SideEffectingIndexOfARun,
       APutThroughAStatementsSideEffectingIndexIsRefused) {
  Run("module top;\n"
      "  int a[4], x, y, i;\n"
      "  initial x = a[i++];\n"
      "  initial y = a[i];\n"
      "endmodule\n");
  vpiHandle side_effecting = RhsOfProcess(By("top"), 0);
  vpiHandle plain = RhsOfProcess(By("top"), 1);
  ASSERT_NE(side_effecting, nullptr);
  ASSERT_NE(plain, nullptr);
  PutThree(side_effecting);
  EXPECT_TRUE(RefusedForASideEffectingIndex());
  PutThree(plain);
  EXPECT_FALSE(RefusedForASideEffectingIndex());
}

TEST_F(SideEffectingIndexOfARun,
       APutThroughAStatementsStateChangingCallIsRefused) {
  Run("module top;\n"
      "  int a[4], x, y;\n"
      "  int count;\n"
      "  function automatic int bump();\n"
      "    count++;\n"
      "    return count;\n"
      "  endfunction\n"
      "  function automatic int next_to(int n);\n"
      "    return n + 1;\n"
      "  endfunction\n"
      "  initial x = a[bump()];\n"
      "  initial y = a[next_to(1)];\n"
      "endmodule\n");
  vpiHandle changing = RhsOfProcess(By("top"), 0);
  vpiHandle unchanging = RhsOfProcess(By("top"), 1);
  ASSERT_NE(changing, nullptr);
  ASSERT_NE(unchanging, nullptr);
  PutThree(changing);
  EXPECT_TRUE(RefusedForASideEffectingIndex());
  PutThree(unchanging);
  EXPECT_FALSE(RefusedForASideEffectingIndex());
}

TEST_F(SideEffectingIndexOfARun,
       APutThroughAConnectionsStateChangingCallIsRefused) {
  Run("module child(input var int x);\n"
      "endmodule\n"
      "module top;\n"
      "  int a[4];\n"
      "  int count;\n"
      "  function automatic int bump();\n"
      "    count++;\n"
      "    return count;\n"
      "  endfunction\n"
      "  function automatic int next_to(int n);\n"
      "    return n + 1;\n"
      "  endfunction\n"
      "  child u(.x(a[bump()]));\n"
      "  child v(.x(a[next_to(1)]));\n"
      "endmodule\n");
  vpiHandle changing = OutsideOfTheOnlyPort(By("top.u"));
  vpiHandle unchanging = OutsideOfTheOnlyPort(By("top.v"));
  ASSERT_NE(changing, nullptr);
  ASSERT_NE(unchanging, nullptr);
  PutThree(changing);
  EXPECT_TRUE(RefusedForASideEffectingIndex());
  PutThree(unchanging);
  EXPECT_FALSE(RefusedForASideEffectingIndex());
}

}  // namespace
}  // namespace delta
