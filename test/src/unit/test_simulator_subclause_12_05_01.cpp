#include <gtest/gtest.h>

#include <array>
#include <cstdint>
#include <format>
#include <string>
#include <string_view>

#include "builders_ast.h"
#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_operand_sweep.h"
#include "helpers_stmt_exec.h"
#include "lexer/token.h"
#include "parser/ast_stmt.h"
#include "simulator/lowerer.h"
#include "simulator/stmt_exec.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

uint64_t RunZInItemDontCare(StmtFixture& f, TokenKind case_kind) {
  auto* result_var = f.ctx.CreateVariable("czit", 32);
  result_var->value = MakeLogic4VecVal(f.arena, 32, 0);

  auto* stmt = f.arena.Create<Stmt>();
  stmt->kind = StmtKind::kCase;
  stmt->case_kind = case_kind;
  stmt->condition = MakeInt(f.arena, 2);

  auto* pat_var = f.ctx.CreateVariable("pat_z", 4);
  pat_var->value = MakeLogic4Vec(f.arena, 4);
  pat_var->value.words[0].aval = 0x02;
  pat_var->value.words[0].bval = 0x01;

  CaseItem item1;
  item1.patterns.push_back(MakeId(f.arena, "pat_z"));
  item1.body = MakeBlockAssign(f.arena, "czit", 77);
  stmt->case_items.push_back(item1);

  CaseItem def;
  def.is_default = true;
  def.body = MakeBlockAssign(f.arena, "czit", 0);
  stmt->case_items.push_back(def);

  RunStmt(stmt, f.ctx, f.arena);
  return result_var->value.ToUint64();
}

uint64_t RunFirstMatchWins(StmtFixture& f, TokenKind case_kind) {
  auto* result_var = f.ctx.CreateVariable("cfm", 32);
  result_var->value = MakeLogic4VecVal(f.arena, 32, 0);

  auto* stmt = f.arena.Create<Stmt>();
  stmt->kind = StmtKind::kCase;
  stmt->case_kind = case_kind;
  stmt->condition = MakeInt(f.arena, 5);

  auto* pat1 = f.ctx.CreateVariable("p1", 8);
  pat1->value = MakeLogic4Vec(f.arena, 8);
  pat1->value.words[0].aval = 0x04;
  pat1->value.words[0].bval = 0x01;

  CaseItem item1;
  item1.patterns.push_back(MakeId(f.arena, "p1"));
  item1.body = MakeBlockAssign(f.arena, "cfm", 10);
  stmt->case_items.push_back(item1);

  CaseItem item2;
  item2.patterns.push_back(MakeInt(f.arena, 5));
  item2.body = MakeBlockAssign(f.arena, "cfm", 20);
  stmt->case_items.push_back(item2);

  RunStmt(stmt, f.ctx, f.arena);
  return result_var->value.ToUint64();
}

TEST(CasexStatementSim, CasexMatchesIgnoringXZ) {
  StmtFixture f;
  auto* result_var = f.ctx.CreateVariable("cx", 32);
  result_var->value = MakeLogic4VecVal(f.arena, 32, 0);

  auto* stmt = f.arena.Create<Stmt>();
  stmt->kind = StmtKind::kCase;
  stmt->case_kind = TokenKind::kKwCasex;

  stmt->condition = MakeInt(f.arena, 2);

  CaseItem item1;
  item1.patterns.push_back(MakeInt(f.arena, 2));
  item1.body = MakeBlockAssign(f.arena, "cx", 1);
  stmt->case_items.push_back(item1);

  CaseItem def;
  def.is_default = true;
  def.body = MakeBlockAssign(f.arena, "cx", 99);
  stmt->case_items.push_back(def);

  RunStmt(stmt, f.ctx, f.arena);
  EXPECT_EQ(result_var->value.ToUint64(), 1u);
}

TEST(CasexStatementSim, CasexNoMatchFallsToDefault) {
  StmtFixture f;
  auto* result_var = f.ctx.CreateVariable("cxd", 32);
  result_var->value = MakeLogic4VecVal(f.arena, 32, 0);

  auto* stmt = f.arena.Create<Stmt>();
  stmt->kind = StmtKind::kCase;
  stmt->case_kind = TokenKind::kKwCasex;
  stmt->condition = MakeInt(f.arena, 5);

  CaseItem item1;
  item1.patterns.push_back(MakeInt(f.arena, 10));
  item1.body = MakeBlockAssign(f.arena, "cxd", 1);
  stmt->case_items.push_back(item1);

  CaseItem def;
  def.is_default = true;
  def.body = MakeBlockAssign(f.arena, "cxd", 99);
  stmt->case_items.push_back(def);

  RunStmt(stmt, f.ctx, f.arena);
  EXPECT_EQ(result_var->value.ToUint64(), 99u);
}

TEST(CasexStatementSim, CasexWithXZInSelector) {
  StmtFixture f;
  auto* result_var = f.ctx.CreateVariable("cxz", 32);
  result_var->value = MakeLogic4VecVal(f.arena, 32, 0);

  auto* sel_var = f.ctx.CreateVariable("sel_xz", 8);
  sel_var->value = MakeLogic4Vec(f.arena, 8);
  sel_var->value.words[0].aval = 0x02;
  sel_var->value.words[0].bval = 0x01;

  auto* stmt = f.arena.Create<Stmt>();
  stmt->kind = StmtKind::kCase;
  stmt->case_kind = TokenKind::kKwCasex;
  stmt->condition = MakeId(f.arena, "sel_xz");

  CaseItem item1;
  item1.patterns.push_back(MakeInt(f.arena, 2));
  item1.body = MakeBlockAssign(f.arena, "cxz", 42);
  stmt->case_items.push_back(item1);

  CaseItem def;
  def.is_default = true;
  def.body = MakeBlockAssign(f.arena, "cxz", 0);
  stmt->case_items.push_back(def);

  RunStmt(stmt, f.ctx, f.arena);
  EXPECT_EQ(result_var->value.ToUint64(), 42u);
}

TEST(CasexStatementSim, CasexXInSelectorTreatedAsDontCare) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] r, x;\n"
      "  initial begin\n"
      "    r = 8'b01100110;\n"
      "    casex (r ^ 8'b0x0x0x0x)\n"
      "      8'b001100xx: x = 8'd1;\n"
      "      8'b1100xx00: x = 8'd2;\n"
      "      default: x = 8'd99;\n"
      "    endcase\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(CasexStatementSim, CasexZInItemTreatedAsDontCare) {
  StmtFixture f;
  EXPECT_EQ(RunZInItemDontCare(f, TokenKind::kKwCasex), 77u);
}

TEST(CasexStatementSim, CasexSymmetricDontCareBothSides) {
  StmtFixture f;
  auto* result_var = f.ctx.CreateVariable("csym", 32);
  result_var->value = MakeLogic4VecVal(f.arena, 32, 0);

  auto* sel_var = f.ctx.CreateVariable("sel_sym", 8);
  sel_var->value = MakeLogic4Vec(f.arena, 8);
  sel_var->value.words[0].aval = 0x28;
  sel_var->value.words[0].bval = 0x03;

  auto* stmt = f.arena.Create<Stmt>();
  stmt->kind = StmtKind::kCase;
  stmt->case_kind = TokenKind::kKwCasex;
  stmt->condition = MakeId(f.arena, "sel_sym");

  auto* pat_var = f.ctx.CreateVariable("pat_sym", 8);
  pat_var->value = MakeLogic4Vec(f.arena, 8);
  pat_var->value.words[0].aval = 0x28;
  pat_var->value.words[0].bval = 0xC0;

  CaseItem item1;
  item1.patterns.push_back(MakeId(f.arena, "pat_sym"));
  item1.body = MakeBlockAssign(f.arena, "csym", 55);
  stmt->case_items.push_back(item1);

  CaseItem def;
  def.is_default = true;
  def.body = MakeBlockAssign(f.arena, "csym", 0);
  stmt->case_items.push_back(def);

  RunStmt(stmt, f.ctx, f.arena);

  EXPECT_EQ(result_var->value.ToUint64(), 55u);
}

TEST(CasexStatementSim, CasexFirstMatchWins) {
  StmtFixture f;
  EXPECT_EQ(RunFirstMatchWins(f, TokenKind::kKwCasex), 10u);
}

TEST(CasexStatementSim, CasexEmptyNoItems) {
  StmtFixture f;
  auto* result_var = f.ctx.CreateVariable("cemp", 32);
  result_var->value = MakeLogic4VecVal(f.arena, 32, 42);

  auto* stmt = f.arena.Create<Stmt>();
  stmt->kind = StmtKind::kCase;
  stmt->case_kind = TokenKind::kKwCasex;
  stmt->condition = MakeInt(f.arena, 1);

  RunStmt(stmt, f.ctx, f.arena);
  EXPECT_EQ(result_var->value.ToUint64(), 42u);
}

TEST(CasexStatementSim, CasexQuestionMarkDontCare) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] ir, x;\n"
      "  initial begin\n"
      "    ir = 8'b10110010;\n"
      "    casex (ir)\n"
      "      8'b1???????: x = 8'd1;\n"
      "      8'b01??????: x = 8'd2;\n"
      "      8'b00010???: x = 8'd3;\n"
      "      default: x = 8'd0;\n"
      "    endcase\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(CasexStatementSim, CasexZInSelectorIsDontCare) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] sel;\n"
      "  logic [7:0] y;\n"
      "  initial begin\n"
      "    sel = 4'bz1z0;\n"
      "    casex (sel)\n"
      "      4'b0100: y = 8'd10;\n"
      "      4'b1100: y = 8'd20;\n"
      "      default: y = 8'd99;\n"
      "    endcase\n"
      "  end\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 10u);
}

TEST(CasezStatementSim, CasezExactMatchWorks) {
  StmtFixture f;
  auto* result_var = f.ctx.CreateVariable("cz", 32);
  result_var->value = MakeLogic4VecVal(f.arena, 32, 0);

  auto* stmt = f.arena.Create<Stmt>();
  stmt->kind = StmtKind::kCase;
  stmt->case_kind = TokenKind::kKwCasez;
  stmt->condition = MakeInt(f.arena, 3);

  CaseItem item1;
  item1.patterns.push_back(MakeInt(f.arena, 3));
  item1.body = MakeBlockAssign(f.arena, "cz", 42);
  stmt->case_items.push_back(item1);

  CaseItem def;
  def.is_default = true;
  def.body = MakeBlockAssign(f.arena, "cz", 0);
  stmt->case_items.push_back(def);

  RunStmt(stmt, f.ctx, f.arena);
  EXPECT_EQ(result_var->value.ToUint64(), 42u);
}

TEST(CasezStatementSim, CasezNoMatchFallsToDefault) {
  StmtFixture f;
  auto* result_var = f.ctx.CreateVariable("czd", 32);
  result_var->value = MakeLogic4VecVal(f.arena, 32, 0);

  auto* stmt = f.arena.Create<Stmt>();
  stmt->kind = StmtKind::kCase;
  stmt->case_kind = TokenKind::kKwCasez;
  stmt->condition = MakeInt(f.arena, 7);

  CaseItem item1;
  item1.patterns.push_back(MakeInt(f.arena, 3));
  item1.body = MakeBlockAssign(f.arena, "czd", 1);
  stmt->case_items.push_back(item1);

  CaseItem def;
  def.is_default = true;
  def.body = MakeBlockAssign(f.arena, "czd", 55);
  stmt->case_items.push_back(def);

  RunStmt(stmt, f.ctx, f.arena);
  EXPECT_EQ(result_var->value.ToUint64(), 55u);
}

TEST(CasezStatementSim, CasezWithZInSelector) {
  StmtFixture f;
  auto* result_var = f.ctx.CreateVariable("czz", 32);
  result_var->value = MakeLogic4VecVal(f.arena, 32, 0);

  auto* sel_var = f.ctx.CreateVariable("sel_z", 8);
  sel_var->value = MakeLogic4Vec(f.arena, 8);
  sel_var->value.words[0].aval = 0x02;
  sel_var->value.words[0].bval = 0x01;

  auto* stmt = f.arena.Create<Stmt>();
  stmt->kind = StmtKind::kCase;
  stmt->case_kind = TokenKind::kKwCasez;
  stmt->condition = MakeId(f.arena, "sel_z");

  CaseItem item1;
  item1.patterns.push_back(MakeInt(f.arena, 2));
  item1.body = MakeBlockAssign(f.arena, "czz", 55);
  stmt->case_items.push_back(item1);

  CaseItem def;
  def.is_default = true;
  def.body = MakeBlockAssign(f.arena, "czz", 0);
  stmt->case_items.push_back(def);

  RunStmt(stmt, f.ctx, f.arena);
  EXPECT_EQ(result_var->value.ToUint64(), 55u);
}

TEST(CasezStatementSim, CasezQuestionMarkDontCare) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] ir, x;\n"
      "  initial begin\n"
      "    ir = 8'b10110010;\n"
      "    casez (ir)\n"
      "      8'b1???????: x = 8'd1;\n"
      "      8'b01??????: x = 8'd2;\n"
      "      8'b00010???: x = 8'd3;\n"
      "      default: x = 8'd0;\n"
      "    endcase\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(CasezStatementSim, CasezSecondItemMatch) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] ir, x;\n"
      "  initial begin\n"
      "    ir = 8'b01110010;\n"
      "    casez (ir)\n"
      "      8'b1???????: x = 8'd1;\n"
      "      8'b01??????: x = 8'd2;\n"
      "      8'b00010???: x = 8'd3;\n"
      "      default: x = 8'd0;\n"
      "    endcase\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 2u);
}

TEST(CasezStatementSim, CasezZInSelectorIsDontCare) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] sel;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    sel = 4'bz1z0;\n"
      "    casez (sel)\n"
      "      4'b0100: x = 8'd10;\n"
      "      4'b1100: x = 8'd20;\n"
      "      default: x = 8'd99;\n"
      "    endcase\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 10u);
}

TEST(CasezStatementSim, CasezXInSelectorStaysSignificant) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] sel;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    sel = 4'bx1x0;\n"
      "    casez (sel)\n"
      "      4'b0100: x = 8'd10;\n"
      "      4'b1100: x = 8'd20;\n"
      "      default: x = 8'd99;\n"
      "    endcase\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 99u);
}

TEST(CasezStatementSim, CasezXInItemStaysSignificant) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] sel;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    sel = 4'b1010;\n"
      "    casez (sel)\n"
      "      4'b1x1x: x = 8'd10;\n"
      "      default: x = 8'd99;\n"
      "    endcase\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 99u);
}

TEST(CasezStatementSim, CasezXOverAOneStaysSignificant) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] sel;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 0;\n"
      "    sel = 4'b1x01;\n"
      "    casez (sel) 4'b1101: x += 1; default: x += 10; endcase\n"
      "    casez (sel) 4'b1x01: x += 100; default: ; endcase\n"
      "    sel = 4'b1101;\n"
      "    casez (sel) 4'b1x01: x += 1; default: x += 20; endcase\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 130u);
}

TEST(CasezStatementSim, CasezDontCareInPatternOnly) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] sel;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    sel = 4'b1010;\n"
      "    casez (sel)\n"
      "      4'b1??0: x = 8'd10;\n"
      "      4'b1010: x = 8'd20;\n"
      "      default: x = 8'd99;\n"
      "    endcase\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 10u);
}

TEST(CasezStatementSim, CasezDontCareInItem) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] sel;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    sel = 4'b1010;\n"
      "    casez (sel)\n"
      "      4'b1z1z: x = 8'd10;\n"
      "      4'b1010: x = 8'd20;\n"
      "      default: x = 8'd99;\n"
      "    endcase\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 10u);
}

TEST(CasezStatementSim, CasezZInItemTreatedAsDontCare) {
  StmtFixture f;
  EXPECT_EQ(RunZInItemDontCare(f, TokenKind::kKwCasez), 77u);
}

TEST(CasezStatementSim, CasezEmptyNoItems) {
  StmtFixture f;
  auto* result_var = f.ctx.CreateVariable("cemp", 32);
  result_var->value = MakeLogic4VecVal(f.arena, 32, 42);

  auto* stmt = f.arena.Create<Stmt>();
  stmt->kind = StmtKind::kCase;
  stmt->case_kind = TokenKind::kKwCasez;
  stmt->condition = MakeInt(f.arena, 1);

  RunStmt(stmt, f.ctx, f.arena);
  EXPECT_EQ(result_var->value.ToUint64(), 42u);
}

TEST(CasezStatementSim, CasezFirstMatchWins) {
  StmtFixture f;
  EXPECT_EQ(RunFirstMatchWins(f, TokenKind::kKwCasez), 10u);
}

TEST(CasezStatementSim, AllSignedExpressionsSignExtend) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "module t;\n"
      "  logic signed [3:0] s = -1;\n"
      "  int x;\n"
      "  initial casez (s) 8'sb1111_1111: x = 1; default: x = 2; endcase\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 1u);
}

TEST(CasexStatementSim, AllSignedExpressionsSignExtend) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "module t;\n"
      "  logic signed [3:0] s = -1;\n"
      "  int x;\n"
      "  initial casex (s) 8'sb1111_1111: x = 1; default: x = 2; endcase\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 1u);
}

TEST(CaseDoNotCareExampleSim, TheCasezExampleCallsTheTaskOfTheFirstMatch) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  logic [7:0] ir;\n"
          "  task instruction1(input logic [7:0] v); $display(\"1 %b\", v); "
          "endtask\n"
          "  task instruction2(input logic [7:0] v); $display(\"2 %b\", v); "
          "endtask\n"
          "  task instruction3(input logic [7:0] v); $display(\"3 %b\", v); "
          "endtask\n"
          "  task instruction4(input logic [7:0] v); $display(\"4 %b\", v); "
          "endtask\n"
          "  task decode(input logic [7:0] v);\n"
          "    ir = v;\n"
          "    casez (ir)\n"
          "      8'b1???????: instruction1(ir);\n"
          "      8'b01??????: instruction2(ir);\n"
          "      8'b00010???: instruction3(ir);\n"
          "      8'b000001??: instruction4(ir);\n"
          "    endcase\n"
          "  endtask\n"
          "  initial begin\n"
          "    decode(8'b1xz00110); decode(8'b01000000); decode(8'b00010101);\n"
          "    decode(8'b00000110); decode(8'b00001000); decode(8'bz0010111);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 1xz00110\n2 01000000\n3 00010101\n4 00000110\n1 z0010111\n");
}

TEST(CaseDoNotCareExampleSim, TheCasexExampleMasksBitsAtRunTime) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  logic [7:0] r, mask;\n"
          "  task stat1; $display(\"stat1\"); endtask\n"
          "  task stat2; $display(\"stat2\"); endtask\n"
          "  task stat3; $display(\"stat3\"); endtask\n"
          "  task stat4; $display(\"stat4\"); endtask\n"
          "  task decode(input logic [7:0] v);\n"
          "    r = v;\n"
          "    mask = 8'bx0x0x0x0;\n"
          "    casex (r ^ mask)\n"
          "      8'b001100xx: stat1;\n"
          "      8'b1100xx00: stat2;\n"
          "      8'b00xx0011: stat3;\n"
          "      8'bxx010100: stat4;\n"
          "    endcase\n"
          "  endtask\n"
          "  initial begin\n"
          "    decode(8'b01100110); decode(8'b00000001); decode(8'b00010100);\n"
          "    decode(8'b01010000); decode(8'b00010000);\n"
          "  end\n"
          "endmodule\n",
          f),
      "stat2\nstat3\nstat4\nstat1\n");
}

void ExpectDoNotCareCase(std::string_view keyword, std::string_view first,
                         std::string_view second,
                         const std::array<uint64_t, 4>& chosen) {
  ExpectInputSweep(std::format("  logic [1:0] sel, y;\n"
                               "  always_comb\n"
                               "    {} (sel)\n"
                               "      {}: y = 1;\n"
                               "      {}: y = 2;\n"
                               "      default: y = 0;\n"
                               "    endcase\n",
                               keyword, first, second),
                   "sel", 4, [&chosen](uint64_t sel) { return chosen[sel]; });
}

TEST(CaseDoNotCareSim, TheFirstItemThatMatchesRunsInAlwaysComb) {
  ExpectDoNotCareCase("casez", "2'b1?", "2'b01", {0, 2, 1, 1});
  ExpectDoNotCareCase("casex", "2'b1x", "2'b01", {0, 2, 1, 1});
  ExpectDoNotCareCase("casez", "2'b1?", "2'b11", {0, 0, 1, 1});
  ExpectDoNotCareCase("casez", "2'd3", "2'd1", {0, 2, 0, 1});
}

TEST(CaseDoNotCareSim, ABitAboveTheSixtyFourthIsCompared) {
  ExpectInputSweep(
      "  logic [70:0] sel = 0;\n"
      "  logic y;\n"
      "  always_comb\n"
      "    casez (sel)\n"
      "      71'h1_0000_0000_0000_0000: y = 1;\n"
      "      default: y = 0;\n"
      "    endcase\n",
      "sel[70:64]", 128, [](uint64_t high) -> uint64_t { return high == 1; });
}

}  // namespace
