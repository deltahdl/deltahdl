#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <string>

#include "fixture_parser.h"
#include "helpers_parser_verify.h"
#include "helpers_reported_error.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

using namespace delta;

namespace {

TEST(TaskAndFunctionParsing, TaskWithInoutPort) {
  auto r = Parse(
      "module m;\n"
      "  task transform(inout logic [7:0] data);\n"
      "    data = data ^ 8'hFF;\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto* tk = FindFunc(r, "transform");
  ASSERT_NE(tk, nullptr);
  ASSERT_EQ(tk->func_args.size(), 1u);
  EXPECT_EQ(tk->func_args[0].direction, Direction::kInout);
}

TEST(TaskAndFunctionParsing, TaskWithNoPorts) {
  auto r = Parse(
      "module m;\n"
      "  task idle();\n"
      "    #10;\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto* tk = FindFunc(r, "idle");
  ASSERT_NE(tk, nullptr);
  EXPECT_EQ(tk->kind, ModuleItemKind::kTaskDecl);
  EXPECT_TRUE(tk->func_args.empty());
}

TEST(TaskDeclParsing, TfPortItemVarWithDirection) {
  auto r = Parse(
      "module m;\n"
      "  task my_task(input var int x);\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  ASSERT_EQ(item->func_args.size(), 1u);
  EXPECT_EQ(item->func_args[0].direction, Direction::kInput);
  EXPECT_EQ(item->func_args[0].name, "x");
}

TEST(TaskDeclParsing, TfPortItemNoNameInPrototype) {
  auto r = Parse(
      "interface ifc;\n"
      "  extern task my_task(input int, output int);\n"
      "endinterface\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->interfaces[0]->items[0];
  ASSERT_EQ(item->func_args.size(), 2u);
}

TEST(BlockItemDeclParsing, BlockItemInTask) {
  auto r = Parse(
      "module m;\n"
      "  task my_task();\n"
      "    int x;\n"
      "    x = 5;\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  EXPECT_EQ(item->kind, ModuleItemKind::kTaskDecl);
  ASSERT_GE(item->func_body_stmts.size(), 1u);
  EXPECT_EQ(item->func_body_stmts[0]->kind, StmtKind::kVarDecl);
}
TEST(TaskDeclParsing, BasicTaskDecl) {
  auto r = Parse(
      "module t;\n"
      "  task my_task(input int x);\n"
      "    $display(\"%d\", x);\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto* mod = r.cu->modules[0];
  ASSERT_EQ(mod->items.size(), 1);
  EXPECT_EQ(mod->items[0]->kind, ModuleItemKind::kTaskDecl);
  EXPECT_EQ(mod->items[0]->name, "my_task");
  ASSERT_EQ(mod->items[0]->func_args.size(), 1);
}

TEST(TaskDeclParsing, TfItemDeclMixed) {
  auto r = Parse(
      "module m;\n"
      "  task my_task;\n"
      "    input int a;\n"
      "    output int b;\n"
      "    int temp;\n"
      "    temp = a + 1;\n"
      "    b = temp;\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  ASSERT_EQ(item->func_args.size(), 2u);
  EXPECT_GE(item->func_body_stmts.size(), 1u);
}

TEST(TaskAndFunctionParsing, MultipleDimsOnFuncArg) {
  auto r = Parse(
      "module m;\n"
      "  task bar(logic mem[16][8]);\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto* tk = FindFunc(r, "bar");
  ASSERT_NE(tk, nullptr);
  ASSERT_EQ(tk->func_args.size(), 1u);
  EXPECT_EQ(tk->func_args[0].unpacked_dims.size(), 2u);
}

TEST(TaskAndFunctionParsing, OldStyleTask) {
  auto r = Parse(
      "module m;\n"
      "  task mytask;\n"
      "    input a;\n"
      "    output b;\n"
      "    b = a;\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto* tk = FindFunc(r, "mytask");
  ASSERT_NE(tk, nullptr);
  ASSERT_EQ(tk->func_args.size(), 2u);
  EXPECT_EQ(tk->func_args[0].direction, Direction::kInput);
  EXPECT_EQ(tk->func_args[1].direction, Direction::kOutput);
}

TEST(TaskAndFunctionParsing, OldStyleTaskMultipleInputs) {
  auto r = Parse(
      "module m;\n"
      "  task add;\n"
      "    input a;\n"
      "    input b;\n"
      "    output c;\n"
      "    c = a + b;\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto* tk = FindFunc(r, "add");
  ASSERT_NE(tk, nullptr);
  ASSERT_EQ(tk->func_args.size(), 3u);
  const Direction kExpected[] = {Direction::kInput, Direction::kInput,
                                 Direction::kOutput};
  for (size_t i = 0; i < 3u; ++i) {
    EXPECT_EQ(tk->func_args[i].direction, kExpected[i]);
  }
}

TEST(TaskAndFunctionParsing, OldStyleTaskPortsWithAPackedRangeAlone) {
  auto r = Parse(
      "module m;\n"
      "  task t;\n"
      "    input [7:0] a, b;\n"
      "    output [3:0] q;\n"
      "    q = a + b;\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto* tk = FindFunc(r, "t");
  ASSERT_NE(tk, nullptr);
  ASSERT_EQ(tk->func_args.size(), 3u);
  const Direction kDirections[] = {Direction::kInput, Direction::kInput,
                                   Direction::kOutput};
  const uint64_t kLefts[] = {7u, 7u, 3u};
  for (size_t i = 0; i < 3u; ++i) {
    EXPECT_EQ(tk->func_args[i].direction, kDirections[i]);
    ASSERT_NE(tk->func_args[i].data_type.packed_dim_left, nullptr);
    EXPECT_EQ(tk->func_args[i].data_type.packed_dim_left->int_val, kLefts[i]);
  }
  EXPECT_EQ(tk->func_args[1].name, "b");
}

TEST(TaskAndFunctionParsing, TaskEndLabel) {
  auto r = Parse(
      "module m;\n"
      "  task do_work(int x);\n"
      "    $display(\"%d\", x);\n"
      "  endtask : do_work\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto* tk = FindFunc(r, "do_work");
  ASSERT_NE(tk, nullptr);
  EXPECT_EQ(tk->kind, ModuleItemKind::kTaskDecl);
}

TEST(TaskAndFunctionParsing, TaskWithTimingControl) {
  auto r = Parse(
      "module m;\n"
      "  task wait_clk(input int n);\n"
      "    repeat (n) @(posedge clk);\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto* tk = FindFunc(r, "wait_clk");
  ASSERT_NE(tk, nullptr);
  EXPECT_EQ(tk->kind, ModuleItemKind::kTaskDecl);
  ASSERT_EQ(tk->func_args.size(), 1u);
  EXPECT_EQ(tk->func_args[0].direction, Direction::kInput);
}

TEST(DeclarationListParsing, ListOfTfVariableIdentifiersTask) {
  auto r = Parse(
      "module m;\n"
      "  task report;\n"
      "    input int addr, data;\n"
      "    output int status;\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  EXPECT_EQ(item->kind, ModuleItemKind::kTaskDecl);
  EXPECT_EQ(item->func_args.size(), 3u);
  EXPECT_EQ(item->func_args[0].direction, Direction::kInput);
  EXPECT_EQ(item->func_args[1].direction, Direction::kInput);
  EXPECT_EQ(item->func_args[2].direction, Direction::kOutput);
}

TEST(TaskDeclParsing, TaskBodyNewStyleEmptyPorts) {
  auto r = Parse(
      "module m;\n"
      "  task my_task();\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  EXPECT_EQ(item->kind, ModuleItemKind::kTaskDecl);
  EXPECT_TRUE(item->func_args.empty());
}

static void VerifyTwoArgTask(ParseResult& r) {
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  ASSERT_EQ(item->func_args.size(), 2u);
  EXPECT_EQ(item->func_args[0].name, "a");
  EXPECT_EQ(item->func_args[0].direction, Direction::kInput);
  EXPECT_EQ(item->func_args[1].name, "b");
}

TEST(TaskDeclParsing, TaskBodyNewStyleWithArgs) {
  auto r = Parse(
      "module m;\n"
      "  task my_task(input int a, input int b);\n"
      "  endtask\n"
      "endmodule\n");
  VerifyTwoArgTask(r);
}

TEST(TaskDeclParsing, TaskBodyNewStyleMultipleDirections) {
  auto r = Parse(
      "module m;\n"
      "  task xfer(input int a, output int b, inout int c, ref int d);\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  VerifyFuncArgDirections(r.cu->modules[0]->items[0],
                          {Direction::kInput, Direction::kOutput,
                           Direction::kInout, Direction::kRef});
}

TEST(TaskDeclParsing, TaskBodyWithEndLabelEmptyPortList) {
  auto r = Parse(
      "module m;\n"
      "  task my_task();\n"
      "  endtask : my_task\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_EQ(r.cu->modules[0]->items[0]->name, "my_task");
}

TEST(TaskDeclParsing, TaskBodyOldStyleTwoInputPorts) {
  auto r = Parse(
      "module m;\n"
      "  task my_task;\n"
      "    input int a;\n"
      "    input int b;\n"
      "    $display(\"a=%0d b=%0d\", a, b);\n"
      "  endtask\n"
      "endmodule\n");
  VerifyTwoArgTask(r);
}

TEST(TaskDeclParsing, TaskBodyOldStyleOutputPort) {
  auto r = Parse(
      "module m;\n"
      "  task my_task;\n"
      "    input int a;\n"
      "    output int b;\n"
      "    b = a * 2;\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  ASSERT_EQ(item->func_args.size(), 2u);
  EXPECT_EQ(item->func_args[1].direction, Direction::kOutput);
}
TEST(DataTypeParsing, VoidTaskReturnType) {
  auto r = Parse(
      "module t;\n"
      "  task do_nothing();\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto* item = FirstItem(r);
  ASSERT_NE(item, nullptr);
  EXPECT_EQ(item->kind, ModuleItemKind::kTaskDecl);
}

TEST(TaskAndFunctionParsing, TaskDefaultDirectionInput) {
  auto r = Parse(
      "module m;\n"
      "  task t(int a, int b);\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  ASSERT_EQ(item->func_args.size(), 2u);
  EXPECT_EQ(item->func_args[0].direction, Direction::kInput);
  EXPECT_EQ(item->func_args[1].direction, Direction::kInput);
}

TEST(TaskAndFunctionParsing, TaskEmptyBody) {
  auto r = Parse(
      "module m;\n"
      "  task empty_task;\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  EXPECT_EQ(item->kind, ModuleItemKind::kTaskDecl);
  EXPECT_TRUE(item->func_body_stmts.empty());
}

TEST(TaskAndFunctionParsing, TaskMultipleStatements) {
  auto r = Parse(
      "module m;\n"
      "  task compute(input int a, output int b, output int c);\n"
      "    b = a + 1;\n"
      "    c = a * 2;\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  ASSERT_GE(item->func_body_stmts.size(), 2u);
}

TEST(TaskAndFunctionParsing, TaskReturnStatement) {
  auto r = Parse(
      "module m;\n"
      "  task t(input int a);\n"
      "    if (a == 0) return;\n"
      "    $display(\"%d\", a);\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(TaskAndFunctionParsing, FormalArgDataTypeInheritedFromPrevious) {
  auto r = Parse(
      "module m;\n"
      "  task t(output logic [15:0] u, v);\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  ASSERT_EQ(item->func_args.size(), 2u);
  EXPECT_EQ(item->func_args[1].name, "v");
  EXPECT_EQ(item->func_args[1].data_type.kind, DataTypeKind::kLogic);
  ASSERT_NE(item->func_args[1].data_type.packed_dim_left, nullptr);
  EXPECT_EQ(item->func_args[1].data_type.packed_dim_left->int_val, 15u);
  ASSERT_NE(item->func_args[1].data_type.packed_dim_right, nullptr);
  EXPECT_EQ(item->func_args[1].data_type.packed_dim_right->int_val, 0u);
}

TEST(TaskAndFunctionParsing, FormalArgInheritsBuiltinType) {
  auto r = Parse(
      "module m;\n"
      "  task t(input int a, b);\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  ASSERT_EQ(item->func_args.size(), 2u);
  EXPECT_EQ(item->func_args[1].name, "b");
  EXPECT_EQ(item->func_args[1].data_type.kind, DataTypeKind::kInt);
}

TEST(TaskAndFunctionParsing, FormalArgExplicitDirectionDefaultsLogic) {
  auto r = Parse(
      "module m;\n"
      "  task t(input int a, output b);\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  ASSERT_EQ(item->func_args.size(), 2u);
  EXPECT_EQ(item->func_args[1].name, "b");
  EXPECT_EQ(item->func_args[1].data_type.kind, DataTypeKind::kLogic);
  EXPECT_EQ(item->func_args[1].data_type.packed_dim_left, nullptr);
}

TEST(TaskAndFunctionParsing, FormalArgListMixedExplicitAndDefault) {
  auto r = Parse(
      "module m;\n"
      "  task mytask3(a, b, output logic [15:0] u, v);\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  ASSERT_EQ(item->func_args.size(), 4u);
  EXPECT_EQ(item->func_args[0].direction, Direction::kInput);
  EXPECT_EQ(item->func_args[0].data_type.kind, DataTypeKind::kLogic);
  EXPECT_EQ(item->func_args[1].direction, Direction::kInput);
  EXPECT_EQ(item->func_args[1].data_type.kind, DataTypeKind::kLogic);
  EXPECT_EQ(item->func_args[2].direction, Direction::kOutput);
  EXPECT_EQ(item->func_args[2].data_type.kind, DataTypeKind::kLogic);
  ASSERT_NE(item->func_args[2].data_type.packed_dim_left, nullptr);
  EXPECT_EQ(item->func_args[2].data_type.packed_dim_left->int_val, 15u);
  EXPECT_EQ(item->func_args[3].direction, Direction::kOutput);
  EXPECT_EQ(item->func_args[3].data_type.kind, DataTypeKind::kLogic);
  ASSERT_NE(item->func_args[3].data_type.packed_dim_left, nullptr);
  EXPECT_EQ(item->func_args[3].data_type.packed_dim_left->int_val, 15u);
}

TEST(TaskAndFunctionParsing, FormalArgDirectionStickyAcrossSwitch) {
  auto r = Parse(
      "module m;\n"
      "  task my_task(input int a, int b, output int c, int d);\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  ASSERT_EQ(item->func_args.size(), 4u);
  EXPECT_EQ(item->func_args[0].direction, Direction::kInput);
  EXPECT_EQ(item->func_args[1].direction, Direction::kInput);
  EXPECT_EQ(item->func_args[2].direction, Direction::kOutput);
  EXPECT_EQ(item->func_args[3].direction, Direction::kOutput);
}

TEST(TaskAndFunctionParsing, FormalArgRequiresIdentifierInTaskBody) {
  auto r = Parse(
      "module m;\n"
      "  task my_task(input int);\n"
      "  endtask\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "tf_port_item shall include a port_identifier", 2, "13.3"));
}

TEST(TaskAndFunctionParsing, FormalArgRequiresIdentifierInFunctionBody) {
  auto r = Parse(
      "module m;\n"
      "  function int f(input int);\n"
      "    return 0;\n"
      "  endfunction\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "tf_port_item shall include a port_identifier", 2, "13.3"));
}

TEST(TaskAndFunctionParsing, FormalArgIdentifierOptionalInPrototype) {
  EXPECT_TRUE(
      ParseOk("interface ifc;\n"
              "  extern task my_task(input int, output int);\n"
              "endinterface\n"));
  EXPECT_TRUE(
      ParseOk("interface ifc;\n"
              "  extern function int f(input int);\n"
              "endinterface\n"));
}

TEST(TaskAndFunctionParsing, RefStaticQualifierStickyInherited) {
  auto r = Parse(
      "module m;\n"
      "  task t(ref static int a, b);\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  ASSERT_EQ(item->func_args.size(), 2u);
  EXPECT_EQ(item->func_args[0].direction, Direction::kRef);
  EXPECT_TRUE(item->func_args[0].is_ref_static);
  EXPECT_EQ(item->func_args[1].direction, Direction::kRef);
  EXPECT_TRUE(item->func_args[1].is_ref_static);
}

TEST(TaskAndFunctionParsing, ConstRefQualifierStickyInherited) {
  auto r = Parse(
      "module m;\n"
      "  task t(const ref int a, b);\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  ASSERT_EQ(item->func_args.size(), 2u);
  EXPECT_EQ(item->func_args[0].direction, Direction::kRef);
  EXPECT_TRUE(item->func_args[0].is_const);
  EXPECT_EQ(item->func_args[1].direction, Direction::kRef);
  EXPECT_TRUE(item->func_args[1].is_const);
}

TEST(TaskAndFunctionParsing,
     RefStaticQualifierNotInheritedAcrossExplicitDirection) {
  auto r = Parse(
      "module m;\n"
      "  task t(ref static int a, ref int b);\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  ASSERT_EQ(item->func_args.size(), 2u);
  EXPECT_TRUE(item->func_args[0].is_ref_static);
  EXPECT_EQ(item->func_args[1].direction, Direction::kRef);
  EXPECT_FALSE(item->func_args[1].is_ref_static);
}

TEST(TaskAndFunctionParsing, VirtualTaskAtModuleScopeRejected) {
  auto r = Parse(
      "module m;\n"
      "  virtual task t;\n"
      "  endtask\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags, "'virtual' is a class method qualifier", 2,
                            "13.3"));
}

TEST(TaskAndFunctionParsing, VirtualTaskAtModuleScopeReportsExactlyOneError) {
  auto r = Parse(
      "module m;\n"
      "  virtual task t;\n"
      "  endtask\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags, "'virtual' is a class method qualifier", 2,
                            "13.3"));
  EXPECT_EQ(r.diags.ErrorCount(), 1U);
}

TEST(TaskAndFunctionParsing, PureVirtualTaskAtModuleScopeRejected) {
  auto r = Parse(
      "module m;\n"
      "  pure virtual task t;\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags, "'virtual' is a class method qualifier", 2,
                            "13.3"));
}

TEST(TaskAndFunctionParsing, FunctionFormalArgDataTypeInherited) {
  auto r = Parse(
      "module m;\n"
      "  function int f(input logic [3:0] x, y);\n"
      "    return 0;\n"
      "  endfunction\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  ASSERT_EQ(item->func_args.size(), 2u);
  EXPECT_EQ(item->func_args[1].name, "y");
  EXPECT_EQ(item->func_args[1].data_type.kind, DataTypeKind::kLogic);
  ASSERT_NE(item->func_args[1].data_type.packed_dim_left, nullptr);
  EXPECT_EQ(item->func_args[1].data_type.packed_dim_left->int_val, 3u);
}

TEST(TaskAndFunctionParsing, FormalWithAPackedDimensionAloneIsLogic) {
  auto r = Parse(
      "module m;\n"
      "  task tk(input [7:0] a, b);\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  ASSERT_EQ(item->func_args.size(), 2u);
  for (size_t i = 0; i < 2; ++i) {
    EXPECT_EQ(item->func_args[i].data_type.kind, DataTypeKind::kLogic);
    ASSERT_NE(item->func_args[i].data_type.packed_dim_left, nullptr);
    EXPECT_EQ(item->func_args[i].data_type.packed_dim_left->int_val, 7u);
    ASSERT_NE(item->func_args[i].data_type.packed_dim_right, nullptr);
    EXPECT_EQ(item->func_args[i].data_type.packed_dim_right->int_val, 0u);
  }
}

TEST(TaskAndFunctionParsing, OldStyleTaskPortAfterABodyDeclaration) {
  auto r = Parse(
      "module m;\n"
      "  task t;\n"
      "    input a;\n"
      "    int n;\n"
      "    output b;\n"
      "    b = a;\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto* tk = FindFunc(r, "t");
  ASSERT_NE(tk, nullptr);
  ASSERT_EQ(tk->func_args.size(), 2u);
  EXPECT_EQ(tk->func_args[0].name, "a");
  EXPECT_EQ(tk->func_args[1].name, "b");
  EXPECT_EQ(tk->func_args[1].direction, Direction::kOutput);
  ASSERT_EQ(tk->func_body_stmts.size(), 2u);
  EXPECT_EQ(tk->func_body_stmts[0]->kind, StmtKind::kVarDecl);
  EXPECT_EQ(tk->func_body_stmts[0]->var_name, "n");
}

TEST(TaskAndFunctionParsing, OldStyleTaskPortAfterAStatementIsReported) {
  auto r = Parse(
      "module m;\n"
      "  task t;\n"
      "    input a;\n"
      "    $display(a);\n"
      "    output b;\n"
      "  endtask\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags,
      "a port declaration cannot follow a statement in a task or function body",
      5, "13.3"));
}

TEST(TaskAndFunctionParsing, PortInTheBodyOfATaskWithAPortListIsReported) {
  auto r = Parse(
      "module m;\n"
      "  task t(input int a);\n"
      "    output int b;\n"
      "    b = a;\n"
      "  endtask\n"
      "  task u();\n"
      "    input c;\n"
      "  endtask\n"
      "endmodule\n");
  const char* msg =
      "a task or function whose ports are listed in parentheses cannot declare "
      "a port in its body";
  EXPECT_TRUE(ReportedError(r.diags, msg, 3, "13.3"));
  EXPECT_TRUE(ReportedError(r.diags, msg, 7, "13.3"));
}

TEST(TaskAndFunctionParsing, BodyDeclarationTypesADirectionOnlyFormal) {
  auto r = Parse(
      "module m;\n"
      "  task mytask2;\n"
      "    output x;\n"
      "    input y;\n"
      "    int x;\n"
      "    logic [3:0] y;\n"
      "    x = y;\n"
      "  endtask\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto* tk = FindFunc(r, "mytask2");
  ASSERT_NE(tk, nullptr);
  ASSERT_EQ(tk->func_args.size(), 2u);
  EXPECT_EQ(tk->func_args[0].data_type.kind, DataTypeKind::kInt);
  EXPECT_EQ(tk->func_args[1].data_type.kind, DataTypeKind::kLogic);
  ASSERT_NE(tk->func_args[1].data_type.packed_dim_left, nullptr);
  EXPECT_EQ(tk->func_args[1].data_type.packed_dim_left->int_val, 3u);
  ASSERT_EQ(tk->func_body_stmts.size(), 1u);
  EXPECT_NE(tk->func_body_stmts[0]->kind, StmtKind::kVarDecl);
}

TEST(TaskDeclParsing, ATaskDeclaredWithADataTypeIsReported) {
  for (const char* type : {"int", "void", "logic [3:0]"}) {
    std::string kw(type);
    auto r = Parse("module m;\n  task " + kw + " t;\n  endtask\nendmodule\n");
    EXPECT_TRUE(ReportedError(
        r.diags,
        "expected identifier, got '" + kw.substr(0, kw.find(' ')) + "'", 2,
        "13.3"))
        << type;
  }
}

TEST(TaskDeclParsing, ATaskDeclaredWithoutADataTypeIsAccepted) {
  for (const char* lifetime : {"", "static ", "automatic "}) {
    auto r = Parse(std::string("module m;\n  task ") + lifetime +
                   "t;\n  endtask\nendmodule\n");
    EXPECT_FALSE(r.has_errors) << lifetime;
  }
}

TEST(TaskDeclParsing, AFormalWithOnlyASigningOrARangeIsLogic) {
  auto r = Parse(
      "module m;\n"
      "  task t(input signed a, signed [3:0] b, c);\n"
      "  endtask\n"
      "endmodule\n");
  EXPECT_FALSE(r.has_errors);
  auto* tk = FindFunc(r, "t");
  ASSERT_NE(tk, nullptr);
  ASSERT_EQ(tk->func_args.size(), 3u);
  for (const auto& arg : tk->func_args) {
    EXPECT_EQ(arg.data_type.kind, DataTypeKind::kLogic) << arg.name;
    EXPECT_TRUE(arg.data_type.is_signed) << arg.name;
    EXPECT_EQ(arg.data_type.packed_dim_left != nullptr, arg.name != "a")
        << arg.name;
  }
}

TEST(TaskDeclParsing, AFormalTakesOneDirection) {
  auto r = Parse(
      "module m;\n"
      "  task t(input output int a);\n"
      "  endtask\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "tf_port_item shall include a port_identifier", 2, "13.3"));
}

}  // namespace
