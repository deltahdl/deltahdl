#include <gtest/gtest.h>

#include <cstddef>
#include <string>

#include "common/types.h"
#include "fixture_parser.h"
#include "fixture_preprocessor.h"
#include "fixture_preprocessor_timescale.h"
#include "helpers_next_module_directives.h"
#include "helpers_reported_error.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

static std::string PreprocessWithPP(const std::string& src, PreprocFixture& f,
                                    Preprocessor& pp) {
  auto fid = f.mgr.AddFile("<test>", src);
  return pp.Preprocess(fid);
}

namespace {

TEST(Preprocessor, Timescale_ParseBasic) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 1ns / 1ps\n", f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  ModuleDirectives next = NextModuleDirectives(pp, f.mgr);
  EXPECT_EQ(next.timescale.unit, TimeUnit::kNs);
  EXPECT_EQ(next.timescale.magnitude, 1);
  EXPECT_EQ(next.timescale.precision, TimeUnit::kPs);
  EXPECT_EQ(next.timescale.prec_magnitude, 1);
}

TEST(Preprocessor, Timescale_ParseMagnitude) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 100us / 10ns\n", f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  ModuleDirectives next = NextModuleDirectives(pp, f.mgr);
  EXPECT_EQ(next.timescale.unit, TimeUnit::kUs);
  EXPECT_EQ(next.timescale.magnitude, 100);
  EXPECT_EQ(next.timescale.precision, TimeUnit::kNs);
  EXPECT_EQ(next.timescale.prec_magnitude, 10);
}

TEST(Preprocessor, Timescale_InvalidUnit) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 1xx / 1ns\n", f, pp);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "invalid `timescale unit", 1,
                            "22.7"));
}

TEST(Preprocessor, Timescale_PrecisionLessPreciseThanUnitNames22_7) {
  PreprocFixture f;
  Preprocess("`timescale 1ns/1us\n", f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "`timescale precision is less precise than the time unit", 1, "22.7"));
}

TEST(Preprocessor, DelayToTicks_Magnitude) {
  TimeScale ts;
  ts.unit = TimeUnit::kUs;
  ts.magnitude = 100;

  EXPECT_EQ(DelayToTicks(5, ts, TimeUnit::kNs), 500000);
}

TEST(DesignBuildingBlockParsing, NoTimescaleDefault) {
  auto r = Preprocess("// no directives\n");
  EXPECT_FALSE(r.has_errors);
  EXPECT_FALSE(r.has_timescale);

  EXPECT_EQ(r.timescale.unit, TimeUnit::kNs);
  EXPECT_EQ(r.timescale.precision, TimeUnit::kNs);
}

TEST(DesignBuildingBlockParsing, DelayConversionWithTimescale) {
  auto r = Preprocess("`timescale 10ns / 1ns\n");
  EXPECT_FALSE(r.has_errors);

  EXPECT_EQ(DelayToTicks(3, r.timescale, r.global_precision), 30u);

  EXPECT_EQ(RealDelayToTicks(1.5, r.timescale, r.global_precision), 15u);
}

TEST(CompilerDirectiveParsing, TimescaleModuleNamePreserved) {
  auto r = ParseWithPreprocessor(
      "`timescale 1ns/1ps\n"
      "module foo;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  ASSERT_EQ(r.cu->modules.size(), 1u);
  EXPECT_EQ(r.cu->modules[0]->name, "foo");
}

TEST(Preprocessor, Timescale_PrecisionLessPreciseThanUnit) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 1ns / 1us\n", f, pp);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "`timescale precision is less precise than the time unit", 1, "22.7"));
}

TEST(Preprocessor, Timescale_PrecisionEqualToUnit) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 1ns / 1ns\n", f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(Preprocessor, Timescale_InvalidMagnitude5) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 5ns / 1ns\n", f, pp);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "invalid `timescale unit", 1,
                            "22.7"));
}

TEST(Preprocessor, Timescale_UnitMissingItsNameOrItsMagnitude) {
  for (const char* unit : {"1", "ns"}) {
    PreprocFixture f;
    Preprocessor pp(f.mgr, f.diag, {});
    PreprocessWithPP(std::string("`timescale ") + unit + " / 1ps\n", f, pp);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "invalid `timescale unit",
                              1, "22.7"))
        << unit;
  }
}

TEST(Preprocessor, Timescale_InvalidMagnitude0) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 0ns / 1ns\n", f, pp);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "invalid `timescale unit", 1,
                            "22.7"));
}

TEST(Preprocessor, Timescale_InvalidMagnitude1000) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 1000ns / 1ns\n", f, pp);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "invalid `timescale unit", 1,
                            "22.7"));
}

TEST(Preprocessor, Timescale_UnitS) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 1s / 1s\n", f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  ModuleDirectives next = NextModuleDirectives(pp, f.mgr);
  EXPECT_EQ(next.timescale.unit, TimeUnit::kS);
}

TEST(Preprocessor, Timescale_UnitMs) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 1ms / 1ms\n", f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  ModuleDirectives next = NextModuleDirectives(pp, f.mgr);
  EXPECT_EQ(next.timescale.unit, TimeUnit::kMs);
}

TEST(Preprocessor, Timescale_UnitPs) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 1ps / 1ps\n", f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  ModuleDirectives next = NextModuleDirectives(pp, f.mgr);
  EXPECT_EQ(next.timescale.unit, TimeUnit::kPs);
}

TEST(Preprocessor, Timescale_UnitFs) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 1fs / 1fs\n", f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  ModuleDirectives next = NextModuleDirectives(pp, f.mgr);
  EXPECT_EQ(next.timescale.unit, TimeUnit::kFs);
}

TEST(Preprocessor, Timescale_SpaceBetweenMagnitudeAndUnit) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 1 ns / 1 ps\n", f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  ModuleDirectives next = NextModuleDirectives(pp, f.mgr);
  EXPECT_EQ(next.timescale.unit, TimeUnit::kNs);
  EXPECT_EQ(next.timescale.precision, TimeUnit::kPs);
}

TEST(Preprocessor, Timescale_LaterOverridesEarlier) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 1ns / 1ps\n`timescale 10us / 1us\n", f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  ModuleDirectives next = NextModuleDirectives(pp, f.mgr);
  EXPECT_EQ(next.timescale.unit, TimeUnit::kUs);
  EXPECT_EQ(next.timescale.magnitude, 10);
}

TEST(Preprocessor, Timescale_IllegalInsideDesignElement) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("module foo;\n`timescale 1ns / 1ps\nendmodule\n", f, pp);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`timescale illegal inside a design element", 2,
                            "22.7"));
}

TEST(Preprocessor, Timescale_IllegalInsideInterface) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("interface ifc;\n`timescale 1ns / 1ps\nendinterface\n", f,
                   pp);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`timescale illegal inside a design element", 2,
                            "22.7"));
}

TEST(Preprocessor, Timescale_IllegalInsidePackage) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("package pkg;\n`timescale 1ns / 1ps\nendpackage\n", f, pp);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`timescale illegal inside a design element", 2,
                            "22.7"));
}

TEST(Preprocessor, Timescale_LegalAfterDesignElementCloses) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("module foo;\nendmodule\n`timescale 1ns / 1ps\n", f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  ModuleDirectives next = NextModuleDirectives(pp, f.mgr);
  EXPECT_TRUE(next.has_timescale);
  EXPECT_EQ(next.timescale.unit, TimeUnit::kNs);
  EXPECT_EQ(next.timescale.precision, TimeUnit::kPs);
}

TEST(Preprocessor, Timescale_IllegalInsideProgram) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("program prg;\n`timescale 1ns / 1ps\nendprogram\n", f, pp);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`timescale illegal inside a design element", 2,
                            "22.7"));
}

TEST(Preprocessor, Timescale_IllegalInsideChecker) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("checker chk;\n`timescale 1ns / 1ps\nendchecker\n", f, pp);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`timescale illegal inside a design element", 2,
                            "22.7"));
}

TEST(Preprocessor, Timescale_IllegalInsidePrimitive) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("primitive prim;\n`timescale 1ns / 1ps\nendprimitive\n", f,
                   pp);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`timescale illegal inside a design element", 2,
                            "22.7"));
}

TEST(Preprocessor, Timescale_IllegalInsideConfig) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("config cfg;\n`timescale 1ns / 1ps\nendconfig\n", f, pp);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`timescale illegal inside a design element", 2,
                            "22.7"));
}

TEST(Preprocessor, Timescale_InvalidPrecisionMagnitude) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 1ns / 5ps\n", f, pp);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "invalid `timescale precision", 1, "22.7"));
}

TEST(Preprocessor, Timescale_PrecisionMagnitude100) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 1us / 100ns\n", f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  ModuleDirectives next = NextModuleDirectives(pp, f.mgr);
  EXPECT_EQ(next.timescale.prec_magnitude, 100);
  EXPECT_EQ(next.timescale.precision, TimeUnit::kNs);
}

TEST(Preprocessor, Timescale_MissingSlash) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 1ns\n", f, pp);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "invalid `timescale format: missing '/'", 1,
                            "22.7"));
}

TEST(Preprocessor, Timescale_MissingPrecisionAfterSlash) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 1ns /\n", f, pp);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "invalid `timescale precision", 1, "22.7"));
}

TEST(Preprocessor, Timescale_GlobalPrecisionTracksFines) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`timescale 1ns / 1ps\n"
      "`timescale 1us / 1ns\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(pp.GlobalPrecision(), TimeUnit::kPs);
}

TEST(Preprocessor, Timescale_InvalidPrecisionUnit) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 1ns / 1xx\n", f, pp);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "invalid `timescale precision", 1, "22.7"));
}

TEST(Preprocessor, Timescale_PrecisionSameUnitLargerMagnitudeError) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 1ns / 10ns\n", f, pp);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "`timescale precision is less precise than the time unit", 1, "22.7"));
}

TEST(Preprocessor, Timescale_PrecisionSameUnitSmallerMagnitudeOk) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("`timescale 10ns / 1ns\n", f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(Preprocessor, Timescale_GlobalPrecisionWithMagnitude) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`timescale 1ns / 1ps\n"
      "`timescale 1ns / 10ps\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(pp.GlobalPrecision(), TimeUnit::kPs);
}

TEST(Preprocessor, Timescale_ResetallThenTimescale) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`timescale 1ns / 1ps\n"
      "`resetall\n"
      "`timescale 1us / 1ns\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  ModuleDirectives next = NextModuleDirectives(pp, f.mgr);
  EXPECT_TRUE(next.has_timescale);
  EXPECT_EQ(next.timescale.unit, TimeUnit::kUs);
  EXPECT_EQ(next.timescale.precision, TimeUnit::kNs);
}

TEST(Preprocessor, Timescale_ResetallClearsTimescale) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`timescale 1ns / 1ps\n"
      "`resetall\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_FALSE(NextModuleDirectives(pp, f.mgr).has_timescale);
}

TEST(Preprocessor, Timescale_RecordedUnderTheHeadersName) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`timescale 1us / 1ns\n"
      "module \ta;\nendmodule\n"
      "module b\n(input x);\nendmodule\n"
      "module c\t(input x);\nendmodule\n"
      "module d#(parameter P = 1);\nendmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  const auto& list = pp.ModuleDirectivesList();
  ASSERT_EQ(list.size(), 4u);
  const char* names[] = {"a", "b", "c", "d"};
  for (size_t i = 0; i < list.size(); ++i) {
    EXPECT_EQ(list[i].module, names[i]);
    EXPECT_TRUE(list[i].has_timescale);
    EXPECT_EQ(list[i].timescale.unit, TimeUnit::kUs);
  }
}

TEST(Preprocessor, Timescale_RecordedAtAPackagesHeader) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`timescale 1us / 1ns\n"
      "package automatic p;\nendpackage\n"
      "`timescale 1ns / 1ps\n"
      "module p;\nendmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  const auto& list = pp.ModuleDirectivesList();
  ASSERT_EQ(list.size(), 2u);
  EXPECT_EQ(list[0].module, "p");
  EXPECT_TRUE(list[0].is_package);
  EXPECT_TRUE(list[0].has_timescale);
  EXPECT_EQ(list[0].timescale.unit, TimeUnit::kUs);
  EXPECT_EQ(list[1].module, "p");
  EXPECT_FALSE(list[1].is_package);
  EXPECT_EQ(list[1].timescale.unit, TimeUnit::kNs);
}

TEST(Preprocessor, Timescale_RecordedAfterAnAttributeInstance) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`timescale 1us / 1ns\n"
      "(* keep *) (* a = 1, b *) module t;\nendmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  const auto& list = pp.ModuleDirectivesList();
  ASSERT_EQ(list.size(), 1u);
  EXPECT_EQ(list[0].module, "t");
  EXPECT_TRUE(list[0].has_timescale);
  EXPECT_EQ(list[0].timescale.unit, TimeUnit::kUs);
}

TEST(Preprocessor, Timescale_RecordedAfterAnAttributeInstanceAcrossLines) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`timescale 1us / 1ns\n"
      "(* keep,\n  a = 1,\n  b *) module t;\nendmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  const auto& list = pp.ModuleDirectivesList();
  ASSERT_EQ(list.size(), 1u);
  EXPECT_EQ(list[0].module, "t");
  EXPECT_EQ(list[0].timescale.unit, TimeUnit::kUs);
}

TEST(Preprocessor, Timescale_RecordedAfterAnEventControlOpeningTheLine) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`timescale 1us / 1ns\n"
      "module a;\n  logic x, y;\n  always @\n(*) x = y; endmodule module b;\n"
      "endmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  const auto& list = pp.ModuleDirectivesList();
  ASSERT_EQ(list.size(), 2u);
  EXPECT_EQ(list[0].module, "a");
  EXPECT_EQ(list[1].module, "b");
}

TEST(Preprocessor, Timescale_RecordedAfterAnEarlierElementOnTheLine) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`timescale 1us / 1ns\n"
      "module a; endmodule package p; endpackage : p (* keep *) interface i;\n"
      "endinterface : i\n"
      "`timescale 1ns / 1ps\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  const auto& list = pp.ModuleDirectivesList();
  ASSERT_EQ(list.size(), 3u);
  EXPECT_EQ(list[0].module, "a");
  EXPECT_EQ(list[1].module, "p");
  EXPECT_TRUE(list[1].is_package);
  EXPECT_EQ(list[2].module, "i");
  for (const auto& d : list) EXPECT_EQ(d.timescale.unit, TimeUnit::kUs);
}

TEST(Preprocessor, Timescale_IllegalInsideASecondElementOnTheLine) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "module a; endmodule module b;\n`timescale 1ns / 1ps\nendmodule\n", f,
      pp);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`timescale illegal inside a design element", 2,
                            "22.7"));
}

TEST(Preprocessor, Timescale_RecordedPastAnyWhiteSpaceAndLifetime) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`timescale 1us / 1ns\n"
      "module\tm1;\nendmodule\n"
      "module\fm2;\nendmodule\n"
      "module  automatic m3;\nendmodule\n"
      "module automatic\tm4;\nendmodule\n"
      "module static m5;\nendmodule\n"
      "interface static i1;\nendinterface\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  const auto& list = pp.ModuleDirectivesList();
  ASSERT_EQ(list.size(), 6u);
  const char* names[] = {"m1", "m2", "m3", "m4", "m5", "i1"};
  for (size_t i = 0; i < list.size(); ++i) {
    EXPECT_EQ(list[i].module, names[i]);
    EXPECT_EQ(list[i].timescale.unit, TimeUnit::kUs);
  }
}

TEST(Preprocessor, Timescale_RecordedForAHeaderSplitAcrossLines) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP(
      "`timescale 1us / 1ns\n"
      "module\n  m;\nendmodule\n"
      "module automatic\n  n;\nendmodule\n",
      f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  const auto& list = pp.ModuleDirectivesList();
  ASSERT_EQ(list.size(), 2u);
  EXPECT_EQ(list[0].module, "m");
  EXPECT_EQ(list[1].module, "n");
  EXPECT_EQ(list[1].timescale.unit, TimeUnit::kUs);
}

TEST(Preprocessor, Timescale_IllegalInsideAHeaderSplitAcrossLines) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessWithPP("module\n  m;\n`timescale 1ns / 1ps\nendmodule\n", f, pp);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`timescale illegal inside a design element", 3,
                            "22.7"));
}

}  // namespace

TEST(Preprocessor, Timescale_UpperCaseUnitIsRejected) {
  PreprocFixture f;
  Preprocess("`timescale 1NS / 1PS\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "invalid `timescale unit", 1,
                            "22.7"));
}

TEST(Preprocessor, Timescale_UpperCasePrecisionIsRejected) {
  PreprocFixture f;
  Preprocess("`timescale 1ns / 1Ps\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "invalid `timescale precision", 1, "22.7"));
}

TEST(Preprocessor, Timescale_NonIntegerMagnitudeIsRejected) {
  PreprocFixture f;
  Preprocess("`timescale 1.0ns / 1ps\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "invalid `timescale unit", 1,
                            "22.7"));
}

TEST(Preprocessor, Timescale_OperandsFromTextMacros) {
  PreprocFixture f;
  auto fid = f.mgr.AddFile(
      "<test>", "`define TU 1us\n`define TP 1ns\n`timescale `TU / `TP\n");
  Preprocessor pp(f.mgr, f.diag, {});
  pp.Preprocess(fid);
  EXPECT_FALSE(f.diag.HasErrors());
  ModuleDirectives next = NextModuleDirectives(pp, f.mgr);
  ASSERT_TRUE(next.has_timescale);
  EXPECT_EQ(next.timescale.unit, TimeUnit::kUs);
  EXPECT_EQ(next.timescale.precision, TimeUnit::kNs);
}

TEST(Preprocessor, Timescale_ReachingAModuleThroughAMacroIsRejected) {
  PreprocFixture f;
  Preprocess("`define TS `timescale 1ns / 1ps\nmodule m;\n`TS\nendmodule\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`timescale illegal inside a design element", 3,
                            "22.7"));
}

TEST(Preprocessor, Timescale_AfterANestedEndmoduleInsideTheOuterIsRejected) {
  PreprocFixture f;
  Preprocess(
      "module outer;\nmodule inner;\nendmodule\n`timescale 1ns / 1ps\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`timescale illegal inside a design element", 4,
                            "22.7"));
}

TEST(Preprocessor, Timescale_InsideAClassAtCompilationUnitScopeIsAccepted) {
  PreprocFixture f;
  Preprocess("class c;\n`timescale 1ns / 1ps\nendclass\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
}
