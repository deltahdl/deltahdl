#include <gtest/gtest.h>

#include <string>
#include <utility>
#include <vector>

#include "elaborator/elaborator.h"
#include "elaborator/rtlir.h"
#include "fixture_simulator.h"
#include "helpers_preprocess_and_get.h"
#include "helpers_reported_error.h"
#include "lexer/lexer.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/ast_specify.h"
#include "parser/parser.h"
#include "simulator/sim_context.h"
#include "simulator/specify.h"
#include "simulator/specify_timing_check.h"

using namespace delta;

namespace {

struct ElaboratedTimingCheck {
  const TimingCheckDecl* decl = nullptr;
  RtlirDesign* design = nullptr;
  bool has_errors = false;
};

const TimingCheckDecl* FirstTimingCheckIn(const ModuleItem* specify_block) {
  for (auto* si : specify_block->specify_items) {
    if (si->kind == SpecifyItemKind::kTimingCheck) return &si->timing_check;
  }
  return nullptr;
}

const TimingCheckDecl* FirstTimingCheckDecl(const CompilationUnit* cu) {
  for (auto* mod : cu->modules) {
    for (auto* item : mod->items) {
      if (item->kind != ModuleItemKind::kSpecifyBlock) continue;
      if (const TimingCheckDecl* decl = FirstTimingCheckIn(item)) return decl;
    }
  }
  return nullptr;
}

ElaboratedTimingCheck ElaborateTimingCheck(const std::string& module_body,
                                           const std::string& specify_body,
                                           SimFixture& f) {
  std::string code =
      "module t(input clk, input data, input clr,\n"
      "         output q);\n" +
      module_body + "  specify\n" + specify_body +
      "\n  endspecify\nendmodule\n";
  auto fid = f.mgr.AddFile("<test>", code);
  Lexer lexer(f.mgr.FileContent(fid), fid, f.diag);
  Parser parser(lexer, f.arena, f.diag);
  auto* cu = parser.Parse();
  Elaborator elab(f.arena, f.diag, cu);
  ElaboratedTimingCheck out;
  out.design = elab.Elaborate(cu->modules.back()->name);
  out.has_errors = f.diag.HasErrors();
  out.decl = FirstTimingCheckDecl(cu);
  return out;
}

void RegisterCheckUnderBothOptions(const std::string& module_body,
                                   const std::string& specify_body,
                                   SimFixture& f, SpecifyManager& on,
                                   SpecifyManager& off) {
  auto c = ElaborateTimingCheck(module_body, specify_body, f);
  ASSERT_NE(c.decl, nullptr);
  ASSERT_NE(c.design, nullptr);
  ASSERT_FALSE(c.has_errors);
  LowerAndRun(c.design, f);

  on.SetTimingCheckInvocationOptions({true, false});
  on.AddTimingCheckUnderOptions(*c.decl, f.ctx, f.arena);
  off.SetTimingCheckInvocationOptions({false, false});
  off.AddTimingCheckUnderOptions(*c.decl, f.ctx, f.arena);
}

TEST(NegativeTimingCheckOptionFromSource, SetupholdNegativeLiteralHonored) {
  SimFixture f;
  auto c = ElaborateTimingCheck(
      "  reg ntf;\n  reg dclk, ddata;\n",
      "    $setuphold(posedge clk, data, -10, 20, ntf, , , dclk, ddata);", f);
  ASSERT_NE(c.decl, nullptr);
  ASSERT_NE(c.design, nullptr);
  ASSERT_FALSE(c.has_errors);
  LowerAndRun(c.design, f);

  SpecifyManager mgr;
  mgr.SetTimingCheckInvocationOptions({true, false});
  mgr.AddTimingCheckUnderOptions(*c.decl, f.ctx, f.arena);

  ASSERT_EQ(mgr.GetTimingChecks().size(), 1u);
  const auto& entry = mgr.GetTimingChecks().front();
  EXPECT_TRUE(entry.negative_timing_check_enabled);
  EXPECT_EQ(entry.signed_limit, -10);
  EXPECT_EQ(entry.signed_limit2, 20);
  EXPECT_EQ(entry.notifier, "ntf");
}

TEST(NegativeTimingCheckOptionFromSource,
     SetupholdNegativeIgnoredWithoutOption) {
  SimFixture f;
  auto c = ElaborateTimingCheck(
      "  reg ntf;\n  reg dclk, ddata;\n",
      "    $setuphold(posedge clk, data, -10, 20, ntf, , , dclk, ddata);", f);
  ASSERT_NE(c.decl, nullptr);
  ASSERT_NE(c.design, nullptr);
  ASSERT_FALSE(c.has_errors);
  LowerAndRun(c.design, f);

  SpecifyManager mgr;
  mgr.SetTimingCheckInvocationOptions({false, false});
  mgr.AddTimingCheckUnderOptions(*c.decl, f.ctx, f.arena);

  const auto& entry = mgr.GetTimingChecks().front();
  EXPECT_FALSE(entry.negative_timing_check_enabled);
  EXPECT_EQ(entry.limit, 0u);
  EXPECT_EQ(entry.limit2, 20u);
}

TEST(NegativeTimingCheckOptionFromSource, NegativeSpecparamLimitGatedByOption) {
  SimFixture f;
  SpecifyManager on, off;
  RegisterCheckUnderBothOptions(
      "  reg ntf;\n",
      "    specparam tsetup = -10, thold = 20;\n"
      "    $setuphold(posedge clk, data, tsetup, thold, ntf);",
      f, on, off);

  EXPECT_TRUE(on.GetTimingChecks().front().negative_timing_check_enabled);
  EXPECT_EQ(on.GetTimingChecks().front().signed_limit, -10);
  EXPECT_EQ(on.GetTimingChecks().front().signed_limit2, 20);

  EXPECT_FALSE(off.GetTimingChecks().front().negative_timing_check_enabled);
  EXPECT_EQ(off.GetTimingChecks().front().limit, 0u);
}

TEST(NegativeTimingCheckOptionFromSource,
     NegativeConstantExpressionGatedPositiveLimitsUnaffected) {
  SimFixture f;
  auto c = ElaborateTimingCheck(
      "  reg ntf;\n",
      "    specparam unit = 5;\n"
      "    $setuphold(posedge clk, data, -(2 * unit), 20, ntf);",
      f);
  ASSERT_NE(c.decl, nullptr);
  ASSERT_NE(c.design, nullptr);
  ASSERT_FALSE(c.has_errors);
  LowerAndRun(c.design, f);

  SpecifyManager mgr;
  mgr.SetTimingCheckInvocationOptions({true, false});
  mgr.AddTimingCheckUnderOptions(*c.decl, f.ctx, f.arena);
  EXPECT_EQ(mgr.GetTimingChecks().front().signed_limit, -10);
  EXPECT_TRUE(mgr.GetTimingChecks().front().negative_timing_check_enabled);

  SimFixture g;
  auto p = ElaborateTimingCheck(
      "  reg ntf;\n", "    $setuphold(posedge clk, data, 10, 20, ntf);", g);
  ASSERT_NE(p.decl, nullptr);
  ASSERT_NE(p.design, nullptr);
  ASSERT_FALSE(p.has_errors);
  LowerAndRun(p.design, g);

  SpecifyManager positive;
  positive.SetTimingCheckInvocationOptions({true, false});
  positive.AddTimingCheckUnderOptions(*p.decl, g.ctx, g.arena);
  EXPECT_FALSE(
      positive.GetTimingChecks().front().negative_timing_check_enabled);
}

TEST(NegativeTimingCheckOptionFromSource,
     DeclaredDelayedSignalsKeepTheLimitsTheOptionGives) {
  SimFixture f;
  auto c = ElaborateTimingCheck(
      "  reg ntf;\n  reg dclk, ddata;\n",
      "    $setuphold(posedge clk, data, -10, -4, ntf, , , dclk, ddata);", f);
  ASSERT_NE(c.decl, nullptr);
  ASSERT_NE(c.design, nullptr);
  ASSERT_FALSE(c.has_errors);
  LowerAndRun(c.design, f);
  EXPECT_EQ(c.decl->delayed_ref, "dclk");
  EXPECT_EQ(c.decl->delayed_data, "ddata");

  SpecifyManager mgr;
  mgr.SetTimingCheckInvocationOptions({true, false});
  mgr.AddTimingCheckUnderOptions(*c.decl, f.ctx, f.arena);
  const auto& entry = mgr.GetTimingChecks().front();
  EXPECT_TRUE(entry.negative_timing_check_enabled);
  EXPECT_EQ(entry.signed_limit, -10);
  EXPECT_EQ(entry.signed_limit2, -4);

  SpecifyManager off;
  off.SetTimingCheckInvocationOptions({false, false});
  off.AddTimingCheckUnderOptions(*c.decl, f.ctx, f.arena);
  EXPECT_FALSE(off.GetTimingChecks().front().negative_timing_check_enabled);
  EXPECT_EQ(off.GetTimingChecks().front().limit, 0u);
  EXPECT_EQ(off.GetTimingChecks().front().limit2, 0u);
}

TEST(NegativeTimingCheckOptionFromSource,
     AllChecksOffSuppressesTheNegativeCheck) {
  SimFixture f;
  auto c = ElaborateTimingCheck(
      "  reg ntf;\n  reg dclk, ddata;\n",
      "    $setuphold(posedge clk, data, -10, 20, ntf, , , dclk, ddata);", f);
  ASSERT_NE(c.decl, nullptr);
  ASSERT_NE(c.design, nullptr);
  ASSERT_FALSE(c.has_errors);
  LowerAndRun(c.design, f);

  SpecifyManager mgr;
  mgr.SetTimingCheckInvocationOptions({true, true});
  mgr.AddTimingCheckUnderOptions(*c.decl, f.ctx, f.arena);
  EXPECT_FALSE(mgr.GetTimingChecks().front().negative_timing_check_enabled);
}

TEST(NegativeTimingCheckOptionFromSource, RecremFollowsTheSameOptionBehavior) {
  SimFixture f;
  auto c = ElaborateTimingCheck(
      "  reg ntf;\n  reg dclr, dclk;\n",
      "    $recrem(posedge clr, posedge clk, -5, 10, ntf, , , dclr, dclk);", f);
  ASSERT_NE(c.decl, nullptr);
  ASSERT_NE(c.design, nullptr);
  ASSERT_FALSE(c.has_errors);
  LowerAndRun(c.design, f);
  EXPECT_EQ(c.decl->delayed_ref, "dclr");
  EXPECT_EQ(c.decl->delayed_data, "dclk");

  SpecifyManager on;
  on.SetTimingCheckInvocationOptions({true, false});
  on.AddTimingCheckUnderOptions(*c.decl, f.ctx, f.arena);
  EXPECT_TRUE(on.GetTimingChecks().front().negative_timing_check_enabled);

  SpecifyManager off;
  off.SetTimingCheckInvocationOptions({false, false});
  off.AddTimingCheckUnderOptions(*c.decl, f.ctx, f.arena);
  EXPECT_FALSE(off.GetTimingChecks().front().negative_timing_check_enabled);
}

TEST(NegativeTimingCheckOptionFromSource, NegativeHoldOnlyGatedByOption) {
  SimFixture f;
  auto c = ElaborateTimingCheck(
      "  reg ntf;\n  reg dclk, ddata;\n",
      "    $setuphold(posedge clk, data, 10, -4, ntf, , , dclk, ddata);", f);
  ASSERT_NE(c.decl, nullptr);
  ASSERT_NE(c.design, nullptr);
  ASSERT_FALSE(c.has_errors);
  LowerAndRun(c.design, f);

  SpecifyManager on;
  on.SetTimingCheckInvocationOptions({true, false});
  on.AddTimingCheckUnderOptions(*c.decl, f.ctx, f.arena);
  const auto& entry = on.GetTimingChecks().front();
  EXPECT_TRUE(entry.negative_timing_check_enabled);
  EXPECT_EQ(entry.signed_limit, 10);
  EXPECT_EQ(entry.signed_limit2, -4);

  SpecifyManager off;
  off.SetTimingCheckInvocationOptions({false, false});
  off.AddTimingCheckUnderOptions(*c.decl, f.ctx, f.arena);
  EXPECT_FALSE(off.GetTimingChecks().front().negative_timing_check_enabled);
  EXPECT_EQ(off.GetTimingChecks().front().limit, 10u);
  EXPECT_EQ(off.GetTimingChecks().front().limit2, 0u);
}

TEST(NegativeTimingCheckOptionFromSource, NegativeMinTypMaxLimitGatedByOption) {
  SimFixture f;
  SpecifyManager on, off;
  RegisterCheckUnderBothOptions(
      "  reg ntf;\n",
      "    specparam lo = -12, mid = -10, hi = -8;\n"
      "    $setuphold(posedge clk, data, (lo:mid:hi), 20, ntf);",
      f, on, off);

  EXPECT_TRUE(on.GetTimingChecks().front().negative_timing_check_enabled);
  EXPECT_EQ(on.GetTimingChecks().front().signed_limit, -10);

  EXPECT_FALSE(off.GetTimingChecks().front().negative_timing_check_enabled);
  EXPECT_EQ(off.GetTimingChecks().front().limit, 0u);
}

TEST(NegativeTimingCheckOptionFromSource,
     RecremNegativeSecondLimitGatedByOption) {
  SimFixture f;
  auto c = ElaborateTimingCheck(
      "  reg ntf;\n  reg dclr, dclk;\n",
      "    $recrem(posedge clr, posedge clk, 10, -5, ntf, , , dclr, dclk);", f);
  ASSERT_NE(c.decl, nullptr);
  ASSERT_NE(c.design, nullptr);
  ASSERT_FALSE(c.has_errors);
  LowerAndRun(c.design, f);

  SpecifyManager on;
  on.SetTimingCheckInvocationOptions({true, false});
  on.AddTimingCheckUnderOptions(*c.decl, f.ctx, f.arena);
  EXPECT_TRUE(on.GetTimingChecks().front().negative_timing_check_enabled);
  EXPECT_EQ(on.GetTimingChecks().front().signed_limit2, -5);

  SpecifyManager off;
  off.SetTimingCheckInvocationOptions({false, false});
  off.AddTimingCheckUnderOptions(*c.decl, f.ctx, f.arena);
  EXPECT_FALSE(off.GetTimingChecks().front().negative_timing_check_enabled);
  EXPECT_EQ(off.GetTimingChecks().front().limit2, 0u);
}

TEST(NegativeTimingCheckOptionFromSource, NonSpecparamNegativeLimitIsRejected) {
  SimFixture f;
  auto from_parameter = ElaborateTimingCheck(
      "  parameter integer PSETUP = -10;\n  reg ntf;\n",
      "    $setuphold(posedge clk, data, PSETUP, 20, ntf);", f);
  ASSERT_NE(from_parameter.decl, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "timing check limit operand",
                            6, "31.2"));

  SimFixture g;
  auto from_localparam = ElaborateTimingCheck(
      "  localparam integer LSETUP = -10;\n  reg ntf;\n",
      "    $setuphold(posedge clk, data, LSETUP, 20, ntf);", g);
  ASSERT_NE(from_localparam.decl, nullptr);
  EXPECT_TRUE(ReportedError(g.diag.Diagnostics(), "timing check limit operand",
                            6, "31.2"));

  SimFixture h;
  auto from_specparam = ElaborateTimingCheck(
      "  reg ntf;\n",
      "    specparam ssetup = -10;\n"
      "    $setuphold(posedge clk, data, ssetup, 20, ntf);",
      h);
  ASSERT_NE(from_specparam.decl, nullptr);
  ASSERT_FALSE(from_specparam.has_errors);
  LowerAndRun(from_specparam.design, h);

  SpecifyManager mgr;
  mgr.SetTimingCheckInvocationOptions({true, false});
  mgr.AddTimingCheckUnderOptions(*from_specparam.decl, h.ctx, h.arena);
  EXPECT_TRUE(mgr.GetTimingChecks().front().negative_timing_check_enabled);
  EXPECT_EQ(mgr.GetTimingChecks().front().signed_limit, -10);
}

TEST(DelayedSignalCopies, UndeclaredDelayedSignalsCopyTheirOriginals) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top(\n"
                 "    output reg clk = 0,\n"
                 "    output reg d = 0);\n"
                 "  reg n = 0; integer t = 0;\n"
                 "  specify\n"
                 "    $setuphold(posedge clk, d, 5, 5, n, , , dclk, dd);\n"
                 "  endspecify\n"
                 "  always @(posedge dclk) t = $time;\n"
                 "  initial begin\n"
                 "    #10 d = 1;\n"
                 "    #10 clk = 1;\n"
                 "    #1 $display(\"%0d %0d\", t, dd);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "20 1\n");
}

TEST(DelayedSignalCopies, VectorAndDeclaredDelayedSignalsCopyWhole) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top(\n"
                 "    output reg clk = 0,\n"
                 "    output reg [3:0] d = 0);\n"
                 "  reg n = 0; wire dclk;\n"
                 "  specify\n"
                 "    $setuphold(posedge clk, d, 5, 5, n, , , dclk, dd);\n"
                 "  endspecify\n"
                 "  initial begin\n"
                 "    #10 d = 4'b1010; clk = 1;\n"
                 "    #1 $display(\"%b %b\", dd, dclk);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1010 1\n");
}

TEST(DelayedSignalCopies, DelayedSignalNamedByOneOfTwoChecksIsShared) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top(\n"
                       "    output reg CLK = 0,\n"
                       "    output reg DATA1 = 0,\n"
                       "    output reg DATA2 = 0);\n"
                       "  specify\n"
                       "    $setuphold(posedge CLK, DATA1, 10, 20,,,, "
                       "del_CLK, del_DATA1);\n"
                       "    $setuphold(posedge CLK, DATA2, 15, 18);\n"
                       "  endspecify\n"
                       "  initial begin\n"
                       "    #50 DATA1 = 1; #50 CLK = 1;\n"
                       "    #1 $display(\"%b %b\", del_CLK, del_DATA1);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 1\n");
}

std::string UndeclaredCopyOf(const std::string& checks,
                             const std::string& value) {
  SimFixture f;
  return RunCapture(
      "module top(output reg clk = 0, output reg [3:0] d = 0);\n"
      "  reg n = 0;\n"
      "  specify\n" +
          checks +
          "  endspecify\n"
          "  initial begin\n"
          "    #10 d = 4'b" +
          value +
          ";\n"
          "    #1 $display(\"%b\", dd);\n"
          "  end\n"
          "endmodule\n",
      f);
}

TEST(DelayedSignalCopies, AnUndeclaredCopyHoldsEveryBitItsChecksName) {
  EXPECT_EQ(UndeclaredCopyOf(
                "    $setuphold(posedge clk, d[1], 5, 5, n, , , dclk, dd[1]);\n"
                "    $setuphold(posedge clk, d[2], 5, 5, n, , , dclk, dd[2]);\n"
                "    $setuphold(posedge clk, d[0], 5, 5, n, , , dclk, "
                "dd[0]);\n",
                "0101"),
            "101\n");
}

TEST(DelayedSignalCopies, AnUndeclaredCopyOfOneBitIsOneBitWide) {
  EXPECT_EQ(UndeclaredCopyOf(
                "    $setuphold(posedge clk, d[2], 5, 5, n, , , dclk, dd);\n",
                "0100"),
            "1\n");
}

std::string DelayedSignalTrace(const std::string& check,
                               TimingCheckInvocationOptions o) {
  SimFixture f;
  f.ctx.AcquireSpecifyManager().SetTimingCheckInvocationOptions(o);
  return PreprocessAndCapture(
      "`timescale 1ns/1ns\n"
      "module top(output reg clk = 0, output reg [1:0] d = 0);\n"
      "  reg n = 0; wire dclk; wire [1:0] dd;\n"
      "  specify\n"
      "    " +
          check +
          "\n"
          "  endspecify\n"
          "  always @(dclk) $display(\"dclk %b %0t\", dclk, $time);\n"
          "  always @(dd) $display(\"dd %b %0t\", dd, $time);\n"
          "  initial begin\n"
          "    #100 clk = 1; #15 d = 2'b11; #20 $display(\"n %b\", n);\n"
          "  end\n"
          "endmodule\n",
      f);
}

constexpr TimingCheckInvocationOptions kAllOff = {true, true};
constexpr TimingCheckInvocationOptions kWithoutTheOption = {false, false};
constexpr TimingCheckInvocationOptions kWithTheOption = {true, false};
constexpr const char* kUndelayedCopies = "dclk 1 100\ndd 11 115\nn 0\n";

TEST(DelayedSignalCopiesRun, AllOffNegativeSetupholdIsSilentAndCopies) {
  EXPECT_EQ(
      DelayedSignalTrace(
          "$setuphold(posedge clk, d, -10, 20, n, , , dclk, dd);", kAllOff),
      kUndelayedCopies);
}

TEST(DelayedSignalCopiesRun, AllOffNegativeRemovalIsSilentAndCopies) {
  EXPECT_EQ(DelayedSignalTrace(
                "$recrem(posedge clk, d, 20, -10, n, , , dclk, dd);", kAllOff),
            kUndelayedCopies);
}

TEST(DelayedSignalCopiesRun, AllOffNegativeRecoveryIsSilentAndCopies) {
  EXPECT_EQ(DelayedSignalTrace(
                "$recrem(posedge clk, d, -10, 20, n, , , dclk, dd);", kAllOff),
            kUndelayedCopies);
}

TEST(DelayedSignalCopiesRun, ReferenceCopyAloneFollowsWithoutTheOption) {
  EXPECT_EQ(
      DelayedSignalTrace("$setuphold(posedge clk, d, -10, 20, n, , , dclk);",
                         kWithoutTheOption),
      "dclk 1 100\nn 1\n");
}

TEST(DelayedSignalCopiesRun, DataCopyAloneFollowsWithoutTheOption) {
  EXPECT_EQ(
      DelayedSignalTrace("$setuphold(posedge clk, d, 20, -10, n, , , , dd);",
                         kWithoutTheOption),
      "dd 11 115\nn 0\n");
}

TEST(DelayedSignalCopiesRun, BitSelectCopiesFollowWithoutTheOption) {
  EXPECT_EQ(DelayedSignalTrace(
                "$setuphold(posedge clk, d[0], 20, -10, n, , , dclk, dd[1]);",
                kWithoutTheOption),
            "dclk 1 100\ndd 1z 115\nn 0\n");
}

TEST(DelayedSignalCopiesRun, ReferenceCopyAloneTakesItsDelayWithTheOption) {
  EXPECT_EQ(
      DelayedSignalTrace("$setuphold(posedge clk, d, -10, 20, n, , , dclk);",
                         kWithTheOption),
      "dclk 1 111\nn 1\n");
}

TEST(DelayedSignalCopiesRun, DataCopyAloneTakesItsDelayWithTheOption) {
  EXPECT_EQ(
      DelayedSignalTrace("$setuphold(posedge clk, d, 20, -10, n, , , , dd);",
                         kWithTheOption),
      "dd 11 126\nn 0\n");
}

TEST(DelayedSignalCopiesRun, BitSelectCopiesTakeTheirDelaysWithTheOption) {
  EXPECT_EQ(DelayedSignalTrace(
                "$setuphold(posedge clk, d[0], 20, -10, n, , , dclk, dd[1]);",
                kWithTheOption),
            "dclk 1 100\ndd 1z 126\nn 0\n");
}

TEST(DelayedSignalCopiesRun, RecremCopiesFollowWithoutTheOption) {
  EXPECT_EQ(
      DelayedSignalTrace("$recrem(posedge clk, d, 20, -10, n, , , dclk, dd);",
                         kWithoutTheOption),
      "dclk 1 100\ndd 11 115\nn 1\n");
  EXPECT_EQ(
      DelayedSignalTrace("$recrem(posedge clk, d, -10, 20, n, , , dclk, dd);",
                         kWithoutTheOption),
      kUndelayedCopies);
}

TEST(DelayedSignalCopiesRun, ACopyToABitItsNetLacksWritesNothing) {
  EXPECT_EQ(DelayedSignalTrace(
                "$setuphold(posedge clk, d[0], 20, -10, n, , , dclk, dd[5]);",
                kWithoutTheOption),
            "dclk 1 100\nn 0\n");
}

std::string CopyOfSelect(const std::string& range, const std::string& select,
                         const std::string& copy_range,
                         const std::string& value) {
  SimFixture f;
  return PreprocessAndCapture(
      "module top(output reg clk = 0,\n"
      "           output reg " +
          range +
          " d = 0);\n"
          "  reg n = 0; wire dclk; wire " +
          copy_range +
          " dd;\n"
          "  specify\n"
          "    $setuphold(posedge clk, d" +
          select +
          ", 1, 1, n, , , dclk, dd);\n"
          "  endspecify\n"
          "  initial begin\n"
          "    #10 d = 8'b" +
          value +
          ";\n"
          "    #10 $display(\"%b\", dd);\n"
          "  end\n"
          "endmodule\n",
      f);
}

TEST(DelayedSignalCopiesRun, APartSelectIsCopiedMostSignificantBitFirst) {
  EXPECT_EQ(CopyOfSelect("[0:7]", "[0:3]", "[0:3]", "1000_0110"), "1000\n");
  EXPECT_EQ(CopyOfSelect("[7:0]", "[7:4]", "[3:0]", "1000_0110"), "1000\n");
}

TEST(DelayedSignalCopiesRun, ABitOutsideItsVectorIsCopiedAsUnknown) {
  EXPECT_EQ(CopyOfSelect("[7:0]", "[9:6]", "[3:0]", "0100_0001"), "xx01\n");
  EXPECT_EQ(CopyOfSelect("[0:7]", "[6:9]", "[0:3]", "0000_0010"), "10xx\n");
  EXPECT_EQ(CopyOfSelect("[7:0]", "[12:9]", "[3:0]", "1111_1111"), "xxxx\n");
  EXPECT_EQ(CopyOfSelect("[7:0]", "[9]", "", "1111_1111"), "x\n");
  EXPECT_EQ(CopyOfSelect("[7:0]", "[7]", "", "1000_0000"), "1\n");
}

std::string CopyOfTwoStateSelect(const std::string& select) {
  SimFixture f;
  return PreprocessAndCapture(
      "interface itf;\n"
      "  logic c = 0; bit [7:0] d = 0;\n"
      "  modport flop(input c, d);\n"
      "endinterface\n"
      "module dtype(itf.flop ch);\n"
      "  reg n = 0; wire dclk, dd;\n"
      "  specify\n"
      "    $setuphold(posedge ch.c, ch.d" +
          select +
          ", 1, 1, n, , , dclk, dd);\n"
          "  endspecify\n"
          "endmodule\n"
          "module top;\n"
          "  itf i();\n"
          "  dtype u(i);\n"
          "  initial begin\n"
          "    #10 i.d = 8'hFF;\n"
          "    #10 $display(\"%b\", u.dd);\n"
          "  end\n"
          "endmodule\n",
      f);
}

TEST(DelayedSignalCopiesRun, ATwoStateBitOutsideItsVectorIsCopiedAsZero) {
  EXPECT_EQ(CopyOfTwoStateSelect("[9]"), "0\n");
  EXPECT_EQ(CopyOfTwoStateSelect("[9:9]"), "x\n");
  EXPECT_EQ(CopyOfTwoStateSelect("[3]"), "1\n");
}

std::string TogglesUnder(const std::string& check,
                         TimingCheckInvocationOptions o) {
  SimFixture f;
  f.ctx.AcquireSpecifyManager().SetTimingCheckInvocationOptions(o);
  const std::string kToggles = PreprocessAndCapture(
      "`timescale 1ns/1ns\n"
      "module top(output reg a = 0, output reg b = 0);\n"
      "  reg n = 0; integer cnt = 0;\n"
      "  specify\n"
      "    " +
          check +
          "\n"
          "  endspecify\n"
          "  always @(n) cnt = cnt + 1;\n"
          "  initial begin\n"
          "    #100 a = 1; #3 b = 1; #3 a = 0; #6 a = 1;\n"
          "    #50 $display(\"%0d\", cnt);\n"
          "  end\n"
          "endmodule\n",
      f);
  return kToggles +
         (FindDiag(f, " violation: ") == nullptr ? "silent" : "reported");
}

TEST(TimingCheckOptionRun, AllOffTurnsEveryKindOfCheckOff) {
  const std::vector<std::pair<std::string, std::string>> kChecks = {
      {"$setup(b, posedge a, 20, n);", "1"},
      {"$hold(posedge a, b, 10, n);", "1"},
      {"$setuphold(posedge a, b, 20, 10, n);", "2"},
      {"$recovery(posedge a, b, 10, n);", "1"},
      {"$removal(posedge a, b, 20, n);", "1"},
      {"$recrem(posedge a, b, 10, 20, n);", "2"},
      {"$skew(posedge a, posedge b, 1, n);", "1"},
      {"$timeskew(posedge a, posedge b, 1, n);", "2"},
      {"$fullskew(posedge a, posedge b, 1, 50, n);", "1"},
      {"$width(posedge a, 10, 0, n);", "1"},
      {"$period(posedge a, 30, n);", "1"},
      {"$nochange(posedge a, b, 0, 0, n);", "1"}};
  for (const auto& [kCheck, kToggles] : kChecks) {
    EXPECT_EQ(TogglesUnder(kCheck, kWithoutTheOption), kToggles + "\nreported")
        << kCheck;
    EXPECT_EQ(TogglesUnder(kCheck, kAllOff), "0\nsilent") << kCheck;
  }
}

}  // namespace
