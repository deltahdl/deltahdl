#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "fixture_specify_manager.h"
#include "helpers_declared_specparams.h"
#include "helpers_specify_path_lookup.h"
#include "parser/ast_specify.h"
#include "parser/ast_type.h"
#include "simulator/sdf_parser.h"
#include "simulator/specify.h"
#include "simulator/specify_path_delay.h"
#include "simulator/specify_sdf.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

bool BuildSpecifyFromSource(const std::string& src, SimFixture& f,
                            SpecifyManager& mgr) {
  auto* cu = RunModuleSource(src, f);
  if (cu == nullptr) return false;
  for (auto* mod : cu->modules) {
    mgr.BindDesignSpecparams(DeclaredSpecparamNames(*mod), f.ctx, f.arena);
    RegisterPathDelays(*mod, f, mgr);
    RegisterTimingChecks(*mod, f, mgr);
    RegisterSpecparamValues(*mod, f, mgr);
  }
  return true;
}

const char* const kDesign =
    "module t(input a, input b, input clk, input d, output y, output z);\n"
    "  reg ntf;\n"
    "  specify\n"
    "    specparam tRise = 11;\n"
    "    (a => y) = 21;\n"
    "    (b => z) = 31;\n"
    "    $setup(d, posedge clk, 41, ntf);\n"
    "    $hold(posedge clk, d, 51, ntf);\n"
    "  endspecify\n"
    "endmodule\n";

uint64_t LimitOf(const SpecifyManager& mgr, TimingCheckKind kind) {
  for (const auto& tc : mgr.GetTimingChecks()) {
    if (tc.kind == kind) return tc.limit;
  }
  return ~0ull;
}

uint64_t SpecparamOf(SimFixture& f, std::string_view name) {
  const Variable* var = f.ctx.FindVariable(name);
  return var == nullptr ? ~0ull : var->value.ToUint64();
}

TimingCheckEntry CheckOfKind(const SpecifyManager& mgr, TimingCheckKind kind) {
  for (const auto& tc : mgr.GetTimingChecks()) {
    if (tc.kind == kind) return tc;
  }
  return TimingCheckEntry{};
}

PathDelay PathBetween(const SpecifyManager& mgr, std::string_view src,
                      std::string_view dst) {
  for (const auto& pd : mgr.GetPathDelays()) {
    if (pd.src_port == src && pd.dst_port == dst) return pd;
  }
  return PathDelay{};
}

SdfAnnotationResult AnnotateFileOnto(const std::string& sdf,
                                     SpecifyManager& mgr) {
  SdfFile file;
  EXPECT_TRUE(ParseSdf(sdf, file));
  return AnnotateSdfToManager(file, mgr, SdfMtm::kTypical);
}

SdfAnnotationResult AnnotateOntoDesign(const std::string& sdf, SimFixture& f,
                                       SpecifyManager& mgr) {
  EXPECT_TRUE(BuildSpecifyFromSource(kDesign, f, mgr));
  return AnnotateFileOnto(sdf, mgr);
}

TEST(SdfAnnotator, EachUnannotatableConstructProducesItsOwnWarning) {
  SdfFile file;
  std::string sdf = R"(
    (DELAYFILE
      (CELL
        (CELLTYPE "buf")
        (INSTANCE u1)
        (DELAY
          (ABSOLUTE
            (DEVICE u1 (10) (20))
            (DEVICE u2 (30) (40))
          )
        )
      )
    )
  )";
  ASSERT_TRUE(ParseSdf(sdf, file));

  SpecifyManager mgr;
  SdfAnnotationResult result =
      AnnotateSdfToManager(file, mgr, SdfMtm::kTypical);

  EXPECT_EQ(result.warnings.size(), 2u);
}

TEST(SdfAnnotator, CondWrappingNonIopathWarns) {
  SdfFile file;
  std::string sdf = R"(
    (DELAYFILE
      (CELL
        (CELLTYPE "buf")
        (INSTANCE u1)
        (DELAY
          (ABSOLUTE
            (COND mode (INTERCONNECT u1.q u2.d (10) (20)))
          )
        )
      )
    )
  )";
  ASSERT_TRUE(ParseSdf(sdf, file));

  SpecifyManager mgr;
  SdfAnnotationResult result =
      AnnotateSdfToManager(file, mgr, SdfMtm::kTypical);

  ASSERT_EQ(result.warnings.size(), 1u);
  EXPECT_NE(result.warnings[0].find("COND"), std::string::npos);
  EXPECT_EQ(mgr.FindInterconnectDelay("u1.q", "u2.d"), nullptr);
}

TEST(SdfAnnotator, CondElseWrappingNonIopathWarns) {
  SdfFile file;
  std::string sdf = R"(
    (DELAYFILE
      (CELL
        (CELLTYPE "buf")
        (INSTANCE u1)
        (DELAY
          (ABSOLUTE
            (CONDELSE (INTERCONNECT u1.q u2.d (10) (20)))
          )
        )
      )
    )
  )";
  ASSERT_TRUE(ParseSdf(sdf, file));

  SpecifyManager mgr;
  SdfAnnotationResult result =
      AnnotateSdfToManager(file, mgr, SdfMtm::kTypical);

  ASSERT_EQ(result.warnings.size(), 1u);
  EXPECT_NE(result.warnings[0].find("CONDELSE"), std::string::npos);
  EXPECT_EQ(mgr.FindInterconnectDelay("u1.q", "u2.d"), nullptr);
}

TEST(SdfAnnotator, LabelWithUnknownModeWarnsAndWritesNoSpecparam) {
  SimFixture f;
  SpecifyManager mgr;
  auto result = AnnotateOntoDesign(R"(
    (DELAYFILE
      (CELL
        (CELLTYPE "t")
        (INSTANCE u1)
        (LABEL (SOMEMODE (tRise 77)))
      )
    )
  )",
                                   f, mgr);

  ASSERT_EQ(result.warnings.size(), 1u);
  EXPECT_NE(result.warnings[0].find("LABEL"), std::string::npos);
  EXPECT_EQ(SpecparamOf(f, "tRise"), 11u);
}

TEST(SdfAnnotator, UnknownTimingCheckKeywordWarnsAndLeavesCheckAlone) {
  SimFixture f;
  SpecifyManager mgr;
  auto result = AnnotateOntoDesign(R"(
    (DELAYFILE
      (CELL
        (CELLTYPE "t")
        (INSTANCE u1)
        (TIMINGCHECK (NOSUCHCHECK d (posedge clk) (5)))
      )
    )
  )",
                                   f, mgr);

  ASSERT_EQ(result.warnings.size(), 1u);
  EXPECT_NE(result.warnings[0].find("NOSUCHCHECK"), std::string::npos);
  ASSERT_EQ(mgr.GetTimingChecks().size(), 2u);
  EXPECT_EQ(LimitOf(mgr, TimingCheckKind::kSetup), 41u);
  EXPECT_EQ(LimitOf(mgr, TimingCheckKind::kHold), 51u);
}

TEST(SdfAnnotator, TimingCheckMatchingNoDeclarationWarns) {
  SimFixture f;
  SpecifyManager mgr;
  auto result = AnnotateOntoDesign(R"(
    (DELAYFILE
      (CELL
        (CELLTYPE "t")
        (INSTANCE u1)
        (TIMINGCHECK (SETUP b (posedge a) (5)))
      )
    )
  )",
                                   f, mgr);

  ASSERT_EQ(result.warnings.size(), 1u);
  EXPECT_NE(result.warnings[0].find("SETUP"), std::string::npos);
  EXPECT_EQ(LimitOf(mgr, TimingCheckKind::kSetup), 41u);
  EXPECT_EQ(LimitOf(mgr, TimingCheckKind::kHold), 51u);
}

TEST(SdfAnnotator, IopathMatchingNoDeclaredPathWarnsAndAddsNoPath) {
  SimFixture f;
  SpecifyManager mgr;
  auto result = AnnotateOntoDesign(
      "(DELAYFILE (CELL (CELLTYPE \"t\") (INSTANCE u1)"
      " (DELAY (ABSOLUTE (IOPATH a z (5))))))",
      f, mgr);

  ASSERT_EQ(result.warnings.size(), 1u);
  EXPECT_NE(result.warnings[0].find("IOPATH"), std::string::npos);
  EXPECT_EQ(mgr.GetPathDelays().size(), 2u);
  EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 21u);
}

TEST(SdfAnnotator, ConditionalIopathMatchingNoDeclaredPathWarns) {
  SimFixture f;
  SpecifyManager mgr;
  auto result = AnnotateOntoDesign(
      "(DELAYFILE (CELL (CELLTYPE \"t\") (INSTANCE u1)"
      " (DELAY (ABSOLUTE (COND en (IOPATH a y (5)))))))",
      f, mgr);

  ASSERT_EQ(result.warnings.size(), 1u);
  EXPECT_NE(result.warnings[0].find("IOPATH"), std::string::npos);
  EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 21u);
}

TEST(SdfAnnotator, PathpulseMatchingNoDeclaredPathWarns) {
  SimFixture f;
  SpecifyManager mgr;
  auto result = AnnotateOntoDesign(
      "(DELAYFILE (CELL (CELLTYPE \"t\") (INSTANCE u1)"
      " (DELAY (ABSOLUTE (PATHPULSE a z (1) (2))))))",
      f, mgr);

  ASSERT_EQ(result.warnings.size(), 1u);
  EXPECT_NE(result.warnings[0].find("PATHPULSE"), std::string::npos);
}

TEST(SdfAnnotator, LabelNamingNoSpecparamWarns) {
  SimFixture f;
  SpecifyManager mgr;
  auto result = AnnotateOntoDesign(
      "(DELAYFILE (CELL (CELLTYPE \"t\") (INSTANCE u1)"
      " (LABEL (ABSOLUTE (tFall 9)))))",
      f, mgr);

  ASSERT_EQ(result.warnings.size(), 1u);
  EXPECT_NE(result.warnings[0].find("tFall"), std::string::npos);
  EXPECT_EQ(SpecparamOf(f, "tRise"), 11u);
}

TEST(SdfAnnotator, CheckCarryingScondWarnsAndTheNextCheckLands) {
  SimFixture f;
  SpecifyManager mgr;
  auto result = AnnotateOntoDesign(
      "(DELAYFILE (CELL (CELLTYPE \"t\") (INSTANCE u1) (TIMINGCHECK"
      " (SETUPHOLD d (posedge clk) (1) (2) (SCOND en))"
      " (SETUP d (posedge clk) (5)))))",
      f, mgr);

  ASSERT_EQ(result.warnings.size(), 1u);
  EXPECT_NE(result.warnings[0].find("SCOND"), std::string::npos);
  EXPECT_EQ(LimitOf(mgr, TimingCheckKind::kSetup), 5u);
}

TEST(SdfAnnotator, TripleLeavingOutTheSelectedMemberLeavesTheValue) {
  SimFixture f;
  SpecifyManager mgr;
  auto result = AnnotateOntoDesign(
      "(DELAYFILE (CELL (CELLTYPE \"t\") (INSTANCE u1)"
      " (DELAY (ABSOLUTE (IOPATH a y (1::3)) (IOPATH b z (9))))))",
      f, mgr);

  EXPECT_TRUE(result.warnings.empty());
  EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 21u);
  EXPECT_EQ(RiseDelayBetween(mgr, "b", "z"), 9u);
}

TEST(SdfAnnotator, TripleLeavingOutMinimumOrMaximumLeavesTheValue) {
  SimFixture f;
  SpecifyManager mgr;
  ASSERT_TRUE(BuildSpecifyFromSource(kDesign, f, mgr));
  SdfFile min_file;
  ASSERT_TRUE(
      ParseSdf("(DELAYFILE (CELL (CELLTYPE \"t\") (INSTANCE u1)"
               " (DELAY (ABSOLUTE (IOPATH a y (:2:3))))))",
               min_file));
  AnnotateSdfToManager(min_file, mgr, SdfMtm::kMinimum);
  SdfFile max_file;
  ASSERT_TRUE(
      ParseSdf("(DELAYFILE (CELL (CELLTYPE \"t\") (INSTANCE u1)"
               " (DELAY (ABSOLUTE (IOPATH b z (1:2:))))))",
               max_file));
  AnnotateSdfToManager(max_file, mgr, SdfMtm::kMaximum);

  EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 21u);
  EXPECT_EQ(RiseDelayBetween(mgr, "b", "z"), 31u);
}

TEST(SdfAnnotator, UnknownDelaySectionModeWarnsAndAnnotatesNothing) {
  SimFixture f;
  SpecifyManager mgr;
  auto result = AnnotateOntoDesign(R"(
    (DELAYFILE
      (CELL
        (CELLTYPE "t")
        (INSTANCE u1)
        (DELAY (SOMEMODE (IOPATH a y (7) (7))))
      )
    )
  )",
                                   f, mgr);

  ASSERT_EQ(result.warnings.size(), 1u);
  EXPECT_NE(result.warnings[0].find("SOMEMODE"), std::string::npos);
  EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 21u);
}

TEST(SdfAnnotator, IopathRetainSubSpecIsIgnoredWhileItsDelaysAnnotate) {
  SimFixture f;
  SpecifyManager mgr;
  auto result = AnnotateOntoDesign(R"(
    (DELAYFILE
      (CELL
        (CELLTYPE "t")
        (INSTANCE u1)
        (DELAY (ABSOLUTE (IOPATH a y (RETAIN (3) (4)) (7) (7))))
      )
    )
  )",
                                   f, mgr);

  EXPECT_TRUE(result.warnings.empty());
  EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 7u);
  EXPECT_EQ(RiseDelayBetween(mgr, "b", "z"), 31u);
}

InterconnectTerminal PortOnNet(const char* name, const char* net,
                               Direction direction) {
  return {.name = name, .net = net, .direction = direction};
}

InterconnectTopology TwoWires() {
  InterconnectTopology topology;
  topology.nets = {{.name = "n", .id = "n"}, {.name = "m", .id = "m"}};
  topology.terminals = {PortOnNet("u1/q", "n", Direction::kOutput),
                        PortOnNet("u2/d", "n", Direction::kInput),
                        PortOnNet("u3/q", "m", Direction::kOutput),
                        PortOnNet("u4/d", "m", Direction::kInput)};
  return topology;
}

TEST(SdfAnnotator, FullySupportedFileWarnsNothing) {
  SimFixture f;
  SpecifyManager mgr;
  mgr.BindDesignInterconnect(TwoWires());
  auto result = AnnotateOntoDesign(R"(
    (DELAYFILE
      (CELL
        (CELLTYPE "t")
        (INSTANCE u1)
        (DELAY
          (ABSOLUTE
            (IOPATH a y (7) (7))
            (INTERCONNECT u1.q u2.d (2) (3))
          )
        )
        (TIMINGCHECK (SETUP d (posedge clk) (5)))
        (LABEL (ABSOLUTE (tRise 9)))
      )
    )
  )",
                                   f, mgr);

  EXPECT_TRUE(result.warnings.empty());
  EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 7u);
  EXPECT_EQ(SpecparamOf(f, "tRise"), 9u);
  ASSERT_EQ(mgr.GetTimingChecks().size(), 2u);
  EXPECT_EQ(LimitOf(mgr, TimingCheckKind::kSetup), 5u);
  EXPECT_EQ(LimitOf(mgr, TimingCheckKind::kHold), 51u);
  EXPECT_NE(mgr.FindInterconnectDelay("u1.q", "u2.d"), nullptr);
}

TEST(SdfAnnotator, TimingenvIsIgnoredWithoutWarnings) {
  SdfFile file;
  std::string sdf = R"(
    (DELAYFILE
      (TIMINGENV
        (PATHCONSTRAINT a b (10))
      )
      (CELL
        (CELLTYPE "buf")
        (INSTANCE u1)
        (DELAY (ABSOLUTE (IOPATH a y (10) (20))))
      )
    )
  )";
  ASSERT_TRUE(ParseSdf(sdf, file));

  SimFixture f;
  SpecifyManager mgr;
  ASSERT_TRUE(BuildSpecifyFromSource(kDesign, f, mgr));
  SdfAnnotationResult result =
      AnnotateSdfToManager(file, mgr, SdfMtm::kTypical);

  EXPECT_TRUE(result.warnings.empty());
  EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 10u);
}

TEST(SdfAnnotator, TimingenvInsideCellIsIgnoredWithoutWarnings) {
  SdfFile file;
  std::string sdf = R"(
    (DELAYFILE
      (CELL
        (CELLTYPE "buf")
        (INSTANCE u1)
        (TIMINGENV
          (PATHCONSTRAINT a b (10))
        )
        (DELAY (ABSOLUTE (IOPATH a y (10) (20))))
      )
    )
  )";
  ASSERT_TRUE(ParseSdf(sdf, file));

  SimFixture f;
  SpecifyManager mgr;
  ASSERT_TRUE(BuildSpecifyFromSource(kDesign, f, mgr));
  SdfAnnotationResult result =
      AnnotateSdfToManager(file, mgr, SdfMtm::kTypical);

  EXPECT_TRUE(result.warnings.empty());
  EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 10u);
}

TEST(SdfAnnotator, HeaderConstructsAreIgnoredWithoutWarnings) {
  SdfFile file;
  std::string sdf = R"(
    (DELAYFILE
      (SDFVERSION "3.0")
      (DESIGN "t")
      (DATE "Tuesday")
      (VENDOR "acme")
      (PROGRAM "delaycalc")
      (VERSION "1.2")
      (DIVIDER .)
      (VOLTAGE 1.8:1.8:1.8)
      (PROCESS "typical")
      (TEMPERATURE 25:25:25)
      (TIMESCALE 1ns)
      (CELL
        (CELLTYPE "buf")
        (INSTANCE u1)
        (DELAY (ABSOLUTE (IOPATH a y (10) (20))))
      )
    )
  )";
  ASSERT_TRUE(ParseSdf(sdf, file));

  SimFixture f;
  SpecifyManager mgr;
  ASSERT_TRUE(BuildSpecifyFromSource(kDesign, f, mgr));
  SdfAnnotationResult result =
      AnnotateSdfToManager(file, mgr, SdfMtm::kTypical);

  EXPECT_TRUE(result.warnings.empty());
  EXPECT_EQ(file.version, "3.0");
  EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 10u);
}

TEST(SdfAnnotator, PartialSdfLeavesUnmentionedDeclaredValuesUnchanged) {
  SimFixture f;
  SpecifyManager mgr;
  auto result = AnnotateOntoDesign(R"(
    (DELAYFILE
      (CELL
        (CELLTYPE "t")
        (INSTANCE u1)
        (DELAY (ABSOLUTE (IOPATH a y (7) (7))))
      )
    )
  )",
                                   f, mgr);

  EXPECT_TRUE(result.warnings.empty());
  EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 7u);
  EXPECT_EQ(RiseDelayBetween(mgr, "b", "z"), 31u);
  EXPECT_EQ(SpecparamOf(f, "tRise"), 11u);
  ASSERT_EQ(mgr.GetTimingChecks().size(), 2u);
  EXPECT_EQ(LimitOf(mgr, TimingCheckKind::kSetup), 41u);
  EXPECT_EQ(LimitOf(mgr, TimingCheckKind::kHold), 51u);
}

TEST(SdfAnnotator, ValuelessSdfLeavesEveryDeclaredValueUnchanged) {
  SimFixture f;
  SpecifyManager mgr;
  auto result = AnnotateOntoDesign(R"(
    (DELAYFILE
      (SDFVERSION "3.0")
      (DESIGN "t")
      (TIMINGENV
        (PATHCONSTRAINT a b (10))
      )
    )
  )",
                                   f, mgr);

  EXPECT_TRUE(result.warnings.empty());
  EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 21u);
  EXPECT_EQ(RiseDelayBetween(mgr, "b", "z"), 31u);
  EXPECT_EQ(SpecparamOf(f, "tRise"), 11u);
  ASSERT_EQ(mgr.GetTimingChecks().size(), 2u);
  EXPECT_EQ(LimitOf(mgr, TimingCheckKind::kSetup), 41u);
  EXPECT_EQ(LimitOf(mgr, TimingCheckKind::kHold), 51u);
}

TEST(SdfAnnotator, EmptySdfPreservesInterconnectDelay) {
  SpecifyManager mgr;
  InterconnectDelay ic;
  ic.src_port = "u1.q";
  ic.dst_port = "u2.d";
  ic.rise = 7;
  ic.fall = 9;
  mgr.AddInterconnectDelay(ic);

  SdfFile empty_file;
  SdfAnnotationResult result =
      AnnotateSdfToManager(empty_file, mgr, SdfMtm::kTypical);

  EXPECT_TRUE(result.warnings.empty());
  const InterconnectDelay* kept = mgr.FindInterconnectDelay("u1.q", "u2.d");
  ASSERT_NE(kept, nullptr);
  EXPECT_EQ(kept->rise, 7u);
  EXPECT_EQ(kept->fall, 9u);
}

TEST(SdfAnnotator, UnmentionedMultiValuePathKeepsEveryTransitionSlot) {
  SimFixture f;
  SpecifyManager mgr;
  ASSERT_TRUE(
      BuildSpecifyFromSource("module t(input a, input b, output y, output z);\n"
                             "  specify\n"
                             "    (a => y) = 21;\n"
                             "    (b => z) = (1, 2, 3, 4, 5, 6);\n"
                             "  endspecify\n"
                             "endmodule\n",
                             f, mgr));
  const PathDelay kBefore = PathBetween(mgr, "b", "z");
  ASSERT_EQ(kBefore.delay_count, 6u);
  ASSERT_NE(kBefore.delays[11], 0u);

  auto result = AnnotateFileOnto(R"(
    (DELAYFILE
      (CELL
        (CELLTYPE "t")
        (INSTANCE u1)
        (DELAY (ABSOLUTE (IOPATH a y (7) (7))))
      )
    )
  )",
                                 mgr);

  EXPECT_TRUE(result.warnings.empty());
  EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 7u);
  const PathDelay kAfter = PathBetween(mgr, "b", "z");
  EXPECT_EQ(kAfter.delay_count, kBefore.delay_count);
  for (int i = 0; i < 12; ++i) {
    EXPECT_EQ(kAfter.delays[i], kBefore.delays[i]) << "transition slot " << i;
  }
}

TEST(SdfAnnotator, UnmentionedSetupholdKeepsBothLimits) {
  SimFixture f;
  SpecifyManager mgr;
  ASSERT_TRUE(BuildSpecifyFromSource(
      "module t(input a, input clk, input d, output y);\n"
      "  reg ntf;\n"
      "  specify\n"
      "    (a => y) = 21;\n"
      "    $setuphold(posedge clk, d, 12, 22, ntf);\n"
      "  endspecify\n"
      "endmodule\n",
      f, mgr));
  const TimingCheckEntry kBefore =
      CheckOfKind(mgr, TimingCheckKind::kSetuphold);
  ASSERT_EQ(kBefore.limit, 12u);
  ASSERT_EQ(kBefore.limit2, 22u);

  auto result = AnnotateFileOnto(R"(
    (DELAYFILE
      (CELL
        (CELLTYPE "t")
        (INSTANCE u1)
        (DELAY (ABSOLUTE (IOPATH a y (7) (7))))
      )
    )
  )",
                                 mgr);

  EXPECT_TRUE(result.warnings.empty());
  EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 7u);
  const TimingCheckEntry kAfter = CheckOfKind(mgr, TimingCheckKind::kSetuphold);
  EXPECT_EQ(kAfter.limit, 12u);
  EXPECT_EQ(kAfter.limit2, 22u);
}

TEST(SdfAnnotator, PathDelayTakenFromSpecparamIsPreserved) {
  SimFixture f;
  SpecifyManager mgr;
  ASSERT_TRUE(
      BuildSpecifyFromSource("module t(input a, input b, output y, output z);\n"
                             "  specify\n"
                             "    specparam tRise = 13;\n"
                             "    (a => y) = tRise;\n"
                             "    (b => z) = 31;\n"
                             "  endspecify\n"
                             "endmodule\n",
                             f, mgr));
  ASSERT_EQ(RiseDelayBetween(mgr, "a", "y"), 13u);

  auto result = AnnotateFileOnto(R"(
    (DELAYFILE
      (CELL
        (CELLTYPE "t")
        (INSTANCE u1)
        (DELAY (ABSOLUTE (IOPATH b z (7) (7))))
      )
    )
  )",
                                 mgr);

  EXPECT_TRUE(result.warnings.empty());
  EXPECT_EQ(RiseDelayBetween(mgr, "b", "z"), 7u);
  EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 13u);
  EXPECT_EQ(SpecparamOf(f, "tRise"), 13u);
}

std::string NetCell(const std::string& entries) {
  return "(DELAYFILE (CELL (CELLTYPE \"net\") (INSTANCE u1)"
         " (DELAY (ABSOLUTE " +
         entries + "))))";
}

TEST(SdfAnnotator, UnmentionedInterconnectSurvivesWhileSiblingIsAnnotated) {
  SpecifyManager mgr;
  mgr.BindDesignInterconnect(TwoWires());
  EXPECT_TRUE(AnnotateFileOnto(NetCell("(INTERCONNECT u1.q u2.d (7) (9))"
                                       " (INTERCONNECT u3.q u4.d (41) (43))"),
                               mgr)
                  .warnings.empty());
  EXPECT_TRUE(AnnotateFileOnto(NetCell("(INTERCONNECT u1.q u2.d (2) (3))"), mgr)
                  .warnings.empty());

  const InterconnectDelay* annotated =
      mgr.FindInterconnectDelay("u1.q", "u2.d");
  ASSERT_NE(annotated, nullptr);
  EXPECT_EQ(annotated->rise, 2u);
  EXPECT_EQ(annotated->fall, 3u);
  const InterconnectDelay* sibling = mgr.FindInterconnectDelay("u3.q", "u4.d");
  ASSERT_NE(sibling, nullptr);
  EXPECT_EQ(sibling->rise, 41u);
  EXPECT_EQ(sibling->fall, 43u);
}

TEST(SdfAnnotator, UnannotatableConstructInLaterCellStillWarns) {
  SdfFile file;
  std::string sdf = R"(
    (DELAYFILE
      (CELL
        (CELLTYPE "buf")
        (INSTANCE u1)
        (DELAY (ABSOLUTE (IOPATH a y (10) (20))))
      )
      (CELL
        (CELLTYPE "buf")
        (INSTANCE u2)
        (DELAY (ABSOLUTE (DEVICE u2 (30) (40))))
      )
    )
  )";
  ASSERT_TRUE(ParseSdf(sdf, file));

  SimFixture f;
  SpecifyManager mgr;
  ASSERT_TRUE(BuildSpecifyFromSource(kDesign, f, mgr));
  SdfAnnotationResult result =
      AnnotateSdfToManager(file, mgr, SdfMtm::kTypical);

  ASSERT_EQ(result.warnings.size(), 1u);
  EXPECT_NE(result.warnings[0].find("DEVICE"), std::string::npos);
  EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 10u);
}

TEST(SdfAnnotator, SilentIgnoredWarnedAndAnnotatedAllCoexist) {
  SimFixture f;
  SpecifyManager mgr;
  auto result = AnnotateOntoDesign(R"(
    (DELAYFILE
      (TIMINGENV
        (PATHCONSTRAINT a b (5))
      )
      (CELL
        (CELLTYPE "t")
        (INSTANCE u1)
        (DELAY
          (ABSOLUTE
            (DEVICE u1 (3) (5))
            (IOPATH a y (1) (2))
          )
        )
      )
    )
  )",
                                   f, mgr);

  EXPECT_EQ(result.warnings.size(), 1u);
  EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 1u);
  EXPECT_EQ(RiseDelayBetween(mgr, "b", "z"), 31u);
}

constexpr const char* kTimingenvConstraints[] = {
    "(PATHCONSTRAINT a y (10))",
    "(PERIODCONSTRAINT clk (20))",
    "(SUM (a y) (b z) (30))",
    "(DIFF (a y) (b z) (5))",
    "(SKEWCONSTRAINT (posedge clk) (2))",
    "(ARRIVAL (posedge clk) a (1) (2) (3) (4))",
    "(DEPARTURE (posedge clk) y (1) (2) (3) (4))",
    "(SLACK a (1) (2) (3) (4))",
    "(WAVEFORM clk 10 (posedge 0 5) (negedge 5 10))",
};

TEST(SdfAnnotator, EveryTimingenvConstraintKindIsIgnoredWithoutWarnings) {
  for (const char* constraint : kTimingenvConstraints) {
    SimFixture f;
    SpecifyManager mgr;
    auto result = AnnotateOntoDesign(
        std::string("(DELAYFILE (CELL (CELLTYPE \"t\") (INSTANCE u1)"
                    " (TIMINGENV ") +
            constraint + ") (DELAY (ABSOLUTE (IOPATH a y (6))))))",
        f, mgr);
    EXPECT_TRUE(result.warnings.empty()) << constraint;
    EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 6u) << constraint;
  }
}

TEST(SdfAnnotator, SpecparamBesideALabelledOneKeepsItsValue) {
  SimFixture f;
  SpecifyManager mgr;
  ASSERT_TRUE(
      BuildSpecifyFromSource("module t(input a, output y);\n"
                             "  specify\n"
                             "    specparam tRise = 11, tFall = 12;\n"
                             "    (a => y) = 21;\n"
                             "  endspecify\n"
                             "endmodule\n",
                             f, mgr));
  auto result = AnnotateFileOnto(
      "(DELAYFILE (CELL (CELLTYPE \"t\") (INSTANCE u1)"
      " (LABEL (ABSOLUTE (tRise 9)))))",
      mgr);
  EXPECT_TRUE(result.warnings.empty());
  EXPECT_EQ(SpecparamOf(f, "tRise"), 9u);
  EXPECT_EQ(SpecparamOf(f, "tFall"), 12u);
}

TEST(SdfAnnotator, LabelNamingARegWarns) {
  SimFixture f;
  SpecifyManager mgr;
  ASSERT_TRUE(
      BuildSpecifyFromSource("module t(input a, output y);\n"
                             "  reg notaspec;\n"
                             "  specify\n"
                             "    specparam tRise = 11;\n"
                             "    (a => y) = 21;\n"
                             "  endspecify\n"
                             "endmodule\n",
                             f, mgr));
  auto result = AnnotateFileOnto(
      "(DELAYFILE (CELL (CELLTYPE \"t\") (INSTANCE u1)"
      " (LABEL (ABSOLUTE (notaspec 9) (tRise 8)))))",
      mgr);
  ASSERT_EQ(result.warnings.size(), 1u);
  EXPECT_NE(result.warnings[0].find("notaspec"), std::string::npos);
  EXPECT_EQ(SpecparamOf(f, "tRise"), 8u);
}

TEST(SdfAnnotator, CheckCarryingCcondWarnsAndTheNextCheckLands) {
  SimFixture f;
  SpecifyManager mgr;
  auto result = AnnotateOntoDesign(
      "(DELAYFILE (CELL (CELLTYPE \"t\") (INSTANCE u1) (TIMINGCHECK"
      " (SETUPHOLD d (posedge clk) (1) (2) (CCOND en))"
      " (SETUP d (posedge clk) (5)))))",
      f, mgr);

  ASSERT_EQ(result.warnings.size(), 1u);
  EXPECT_NE(result.warnings[0].find("CCOND"), std::string::npos);
  EXPECT_EQ(LimitOf(mgr, TimingCheckKind::kSetup), 5u);
}

TEST(SdfAnnotator, CondelseIopathWithNoIfnonePathWarns) {
  SimFixture f;
  SpecifyManager mgr;
  auto result = AnnotateOntoDesign(
      "(DELAYFILE (CELL (CELLTYPE \"t\") (INSTANCE u1)"
      " (DELAY (ABSOLUTE (CONDELSE (IOPATH a y (13) (17)))))))",
      f, mgr);

  ASSERT_EQ(result.warnings.size(), 1u);
  EXPECT_NE(result.warnings[0].find("IOPATH delay from a to y"),
            std::string::npos);
  EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 21u);
}

TEST(SdfAnnotator, PathpulsepercentMatchingNoDeclaredPathWarns) {
  SimFixture f;
  SpecifyManager mgr;
  auto result = AnnotateOntoDesign(
      "(DELAYFILE (CELL (CELLTYPE \"t\") (INSTANCE u1)"
      " (DELAY (ABSOLUTE (PATHPULSEPERCENT a z (25) (35))))))",
      f, mgr);

  ASSERT_EQ(result.warnings.size(), 1u);
  EXPECT_NE(result.warnings[0].find("PATHPULSEPERCENT"), std::string::npos);
}

TEST(SdfAnnotator, IncrementIopathMatchingNoDeclaredPathWarns) {
  SimFixture f;
  SpecifyManager mgr;
  auto result = AnnotateOntoDesign(
      "(DELAYFILE (CELL (CELLTYPE \"t\") (INSTANCE u1)"
      " (DELAY (INCREMENT (IOPATH a z (3)) (IOPATH a y (4))))))",
      f, mgr);

  ASSERT_EQ(result.warnings.size(), 1u);
  EXPECT_NE(result.warnings[0].find("IOPATH"), std::string::npos);
  EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 25u);
  EXPECT_EQ(mgr.GetPathDelays().size(), 2u);
}

TEST(SdfAnnotator, IgnoredConstructMayHoldTokensOfAnyKind) {
  SimFixture f;
  SpecifyManager mgr;
  auto result = AnnotateOntoDesign(
      "(DELAYFILE (VOLTAGE -:-x:5.) (CELL (CELLTYPE \"t\") (INSTANCE u1)"
      " (DELAY (ABSOLUTE (IOPATH a y (6))))))",
      f, mgr);
  EXPECT_TRUE(result.warnings.empty());
  EXPECT_EQ(RiseDelayBetween(mgr, "a", "y"), 6u);
}

TEST(SdfAnnotator, TripleGivingOnlyItsMaximumLeavesTheOthers) {
  const auto kRiseUnder = [](const char* value, SdfMtm mtm) {
    SimFixture f;
    SpecifyManager mgr;
    EXPECT_TRUE(
        BuildSpecifyFromSource("module t(input a, output y);\n"
                               "  specify\n"
                               "    (a => y) = 3;\n"
                               "  endspecify\n"
                               "endmodule\n",
                               f, mgr));
    SdfFile file;
    EXPECT_TRUE(
        ParseSdf(std::string("(DELAYFILE (CELL (CELLTYPE \"t\") (INSTANCE u1)"
                             " (DELAY (ABSOLUTE (IOPATH a y ") +
                     value + ")))))",
                 file));
    EXPECT_TRUE(AnnotateSdfToManager(file, mgr, mtm).warnings.empty());
    return RiseDelayBetween(mgr, "a", "y");
  };
  EXPECT_EQ(kRiseUnder("(::7)", SdfMtm::kMaximum), 7u);
  EXPECT_EQ(kRiseUnder("(::7)", SdfMtm::kTypical), 3u);
  EXPECT_EQ(kRiseUnder("(::7)", SdfMtm::kMinimum), 3u);
  EXPECT_EQ(kRiseUnder("(::)", SdfMtm::kMaximum), 3u);
}

}  // namespace
