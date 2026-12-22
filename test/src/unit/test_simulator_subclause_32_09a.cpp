#include <gtest/gtest.h>

#include <cstddef>
#include <iterator>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

#include "simulator/sdf_parser.h"

using namespace delta;

namespace {

TEST(SdfParser, ParseEmptyFile) {
  SdfFile file;
  bool ok = ParseSdf("(DELAYFILE)", file);
  EXPECT_TRUE(ok);
  EXPECT_TRUE(file.cells.empty());
}

TEST(SdfParser, ParseVersion) {
  SdfFile file;
  bool ok = ParseSdf(R"((DELAYFILE (SDFVERSION "4.0")))", file);
  EXPECT_TRUE(ok);
  EXPECT_EQ(file.version, "4.0");
}

TEST(SdfParser, ParseDesign) {
  SdfFile file;
  bool ok = ParseSdf(R"((DELAYFILE (DESIGN "top")))", file);
  EXPECT_TRUE(ok);
  EXPECT_EQ(file.design, "top");
}

TEST(SdfMtmKeyword, UnknownStringIsRejectedAndLeavesOutputUntouched) {
  SdfMtmKeyword out = SdfMtmKeyword::kTypical;
  EXPECT_FALSE(ParseSdfMtmKeyword("BOGUS", out));
  EXPECT_EQ(out, SdfMtmKeyword::kTypical);
}

TEST(SdfScaleTypeParser, UnknownStringIsRejectedAndLeavesOutputUntouched) {
  SdfScaleType out = SdfScaleType::kFromTypical;
  EXPECT_FALSE(ParseSdfScaleType("FROM_NOWHERE", out));
  EXPECT_EQ(out, SdfScaleType::kFromTypical);
}

TEST(SdfScaleFactorsParser, SingleValueBroadcastsAcrossAllThreeFactorSlots) {
  SdfScaleFactors out;
  EXPECT_TRUE(ParseSdfScaleFactors("1.6", out));
  EXPECT_DOUBLE_EQ(out.min_factor, 1.6);
  EXPECT_DOUBLE_EQ(out.typ_factor, 1.6);
  EXPECT_DOUBLE_EQ(out.max_factor, 1.6);
}

TEST(SdfScaleFactorsParser, TwoValuePartialTripletBroadcastsTypicalIntoMax) {
  SdfScaleFactors out;
  EXPECT_TRUE(ParseSdfScaleFactors("1.6:1.4", out));
  EXPECT_DOUBLE_EQ(out.min_factor, 1.6);
  EXPECT_DOUBLE_EQ(out.typ_factor, 1.4);
  EXPECT_DOUBLE_EQ(out.max_factor, 1.4);
}

TEST(SdfScaleFactorsParser, MalformedInputIsRejectedAndDoesNotMutateDefaults) {
  SdfScaleFactors out;
  EXPECT_FALSE(ParseSdfScaleFactors("not-a-number", out));
  EXPECT_DOUBLE_EQ(out.min_factor, 1.0);
  EXPECT_DOUBLE_EQ(out.typ_factor, 1.0);
  EXPECT_DOUBLE_EQ(out.max_factor, 1.0);
}

TEST(SdfScaling, ZeroFactorClampsScaledValueToZero) {
  SdfDelayValue v;
  v.min_val = 100;
  v.typ_val = 200;
  v.max_val = 300;
  SdfScaleFactors f;
  f.min_factor = 0.0;
  f.typ_factor = 0.0;
  f.max_factor = 0.0;
  auto out = ApplySdfScaling(v, SdfScaleType::kFromMtm, f);
  EXPECT_EQ(out.min_val, 0u);
  EXPECT_EQ(out.typ_val, 0u);
  EXPECT_EQ(out.max_val, 0u);
}

TEST(SdfScaling, ScalingKeepsEachMembersSign) {
  SdfDelayValue v;
  v.min_val = 1;
  v.typ_val = 2;
  v.max_val = 3;
  v.typ_negative = true;
  SdfScaleFactors f;
  auto mtm = ApplySdfScaling(v, SdfScaleType::kFromMtm, f);
  EXPECT_FALSE(mtm.min_negative);
  EXPECT_TRUE(mtm.typ_negative);
  EXPECT_FALSE(mtm.max_negative);
  EXPECT_EQ(mtm.typ_val, 2u);
  auto typ = ApplySdfScaling(v, SdfScaleType::kFromTypical, f);
  EXPECT_TRUE(typ.min_negative);
  EXPECT_TRUE(typ.typ_negative);
  EXPECT_TRUE(typ.max_negative);
}

TEST(SdfRealValues, RealValuesAndTheTimescaleHeaderAreRead) {
  SdfFile file;
  ASSERT_TRUE(ParseSdf(R"(
    (DELAYFILE
      (TIMESCALE 100ps)
      (CELL (CELLTYPE "buf") (INSTANCE u1)
        (DELAY (ABSOLUTE (IOPATH A Z (2.5) (1.3))))))
  )",
                       file));
  EXPECT_TRUE(file.unannotatable.empty());
  EXPECT_DOUBLE_EQ(file.timescale_seconds, 100e-12);
  ASSERT_EQ(file.cells.size(), 1u);
  ASSERT_EQ(file.cells[0].iopaths.size(), 1u);
  EXPECT_DOUBLE_EQ(file.cells[0].iopaths[0].rise.typ_real, 2.5);
  EXPECT_DOUBLE_EQ(file.cells[0].iopaths[0].fall.typ_real, 1.3);

  SdfFile spaced;
  ASSERT_TRUE(ParseSdf("(DELAYFILE (TIMESCALE 1 ns))", spaced));
  EXPECT_DOUBLE_EQ(spaced.timescale_seconds, 1e-9);
  SdfFile none;
  ASSERT_TRUE(ParseSdf("(DELAYFILE)", none));
  EXPECT_DOUBLE_EQ(none.timescale_seconds, 0.0);
}

TEST(SdfRealValues, ScalingReadsTheExactMagnitude) {
  SdfDelayValue v;
  v.min_val = v.typ_val = v.max_val = 3;
  v.min_real = v.typ_real = v.max_real = 2.5;
  SdfScaleFactors f;
  f.min_factor = f.typ_factor = f.max_factor = 1000.0;
  auto out = ApplySdfScaling(v, SdfScaleType::kFromMtm, f);
  EXPECT_EQ(out.typ_val, 2500u);
}

TEST(SdfScaling, PulsePercentagesAreNotScaled) {
  SdfFile file;
  ASSERT_TRUE(ParseSdf(
      "(DELAYFILE (CELL (CELLTYPE \"m\") (INSTANCE u) (DELAY (ABSOLUTE "
      "(PATHPULSEPERCENT a y (25) (50)) (PATHPULSE a y (2) (3))))))",
      file));
  SdfScaleFactors factors;
  ASSERT_TRUE(ParseSdfScaleFactors("2:2:2", factors));
  const SdfFile kScaled = ScaleSdfFile(file, SdfScaleType::kFromMtm, factors);
  ASSERT_EQ(kScaled.cells.size(), 1u);
  ASSERT_EQ(kScaled.cells[0].pulse_limits.size(), 2u);
  EXPECT_EQ(kScaled.cells[0].pulse_limits[0].reject.typ_val, 25u);
  EXPECT_EQ(kScaled.cells[0].pulse_limits[0].error.typ_val, 50u);
  EXPECT_EQ(kScaled.cells[0].pulse_limits[1].reject.typ_val, 4u);
  EXPECT_EQ(kScaled.cells[0].pulse_limits[1].error.typ_val, 6u);
}

SdfMtmKeyword MtmKeywordOf(const std::string& text) {
  SdfMtmKeyword out = SdfMtmKeyword::kToolControl;
  EXPECT_TRUE(ParseSdfMtmKeyword(text, out)) << text;
  return out;
}

TEST(SdfMtmKeyword, EveryKeywordOfTheTableIsRead) {
  EXPECT_EQ(MtmKeywordOf("MAXIMUM"), SdfMtmKeyword::kMaximum);
  EXPECT_EQ(MtmKeywordOf("MINIMUM"), SdfMtmKeyword::kMinimum);
  EXPECT_EQ(MtmKeywordOf("TYPICAL"), SdfMtmKeyword::kTypical);
  SdfMtmKeyword tool = SdfMtmKeyword::kTypical;
  EXPECT_TRUE(ParseSdfMtmKeyword("TOOL_CONTROL", tool));
  EXPECT_EQ(tool, SdfMtmKeyword::kToolControl);
}

SdfScaleType ScaleTypeOf(const std::string& text) {
  SdfScaleType out = SdfScaleType::kFromMtm;
  EXPECT_TRUE(ParseSdfScaleType(text, out)) << text;
  return out;
}

TEST(SdfScaleTypeParser, EveryKeywordOfTheTableIsRead) {
  EXPECT_EQ(ScaleTypeOf("FROM_MAXIMUM"), SdfScaleType::kFromMaximum);
  EXPECT_EQ(ScaleTypeOf("FROM_MINIMUM"), SdfScaleType::kFromMinimum);
  EXPECT_EQ(ScaleTypeOf("FROM_TYPICAL"), SdfScaleType::kFromTypical);
  SdfScaleType mtm = SdfScaleType::kFromTypical;
  EXPECT_TRUE(ParseSdfScaleType("FROM_MTM", mtm));
  EXPECT_EQ(mtm, SdfScaleType::kFromMtm);
}

TEST(SdfScaleFactorsParser, ThreeFactorsMayBeSpacedAndSigned) {
  SdfScaleFactors out;
  EXPECT_TRUE(ParseSdfScaleFactors(" +1.5 : 2 :\t.25 ", out));
  EXPECT_DOUBLE_EQ(out.min_factor, 1.5);
  EXPECT_DOUBLE_EQ(out.typ_factor, 2.0);
  EXPECT_DOUBLE_EQ(out.max_factor, 0.25);
}

TEST(SdfScaleFactorsParser, AnEmptyStringHoldsTheDefaults) {
  SdfScaleFactors out;
  out.min_factor = out.typ_factor = out.max_factor = 9.0;
  EXPECT_TRUE(ParseSdfScaleFactors("", out));
  EXPECT_DOUBLE_EQ(out.min_factor, 1.0);
  EXPECT_DOUBLE_EQ(out.typ_factor, 1.0);
  EXPECT_DOUBLE_EQ(out.max_factor, 1.0);
}

TEST(SdfScaleFactorsParser, AFactorThatIsNoNumberIsRejectedInAnyPlace) {
  SdfScaleFactors out;
  for (const char* text :
       {"x", ".", "+", "  ", "1.6:", "1.6:x", "1.6:1.4:", "1.6:1.4:x"}) {
    EXPECT_FALSE(ParseSdfScaleFactors(text, out)) << text;
  }
}

const char* const kEveryEntryKind = R"(
  (DELAYFILE (CELL (CELLTYPE "mix") (INSTANCE u1)
    (DELAY (ABSOLUTE
      (IOPATH a y (1) (2) (3))
      (IOPATH b y ((4) (5) (6)) ((4)))
      (INTERCONNECT s d (7) (8))
      (PORT e ((9) (10) (11)) ((9)))
      (DEVICE y (12) (13) (14))
      (DEVICE (15) (16))
      (PATHPULSE a y (17) (18))
      (PATHPULSEPERCENT b y (25) (35))))
    (TIMINGCHECK (SETUPHOLD a (posedge c) (19) (20)))
    (LABEL (ABSOLUTE (tp 21)))))
)";

TEST(SdfScaling, EveryTimeOfACellIsScaledAndOnlyTimesAreConverted) {
  SdfFile file;
  ASSERT_TRUE(ParseSdf(kEveryEntryKind, file));
  SdfScaleFactors twice;
  ASSERT_TRUE(ParseSdfScaleFactors("2", twice));
  const SdfFile kScaled =
      ScaleSdfFile(file, SdfScaleType::kFromMtm, twice, 10.0);
  ASSERT_EQ(kScaled.cells.size(), 1u);
  const SdfCell& cell = kScaled.cells[0];

  ASSERT_EQ(cell.iopaths.size(), 2u);
  EXPECT_EQ(cell.iopaths[0].rise.typ_val, 20u);
  EXPECT_EQ(cell.iopaths[0].fall.typ_val, 40u);
  EXPECT_EQ(cell.iopaths[0].turnoff.typ_val, 60u);
  ASSERT_EQ(cell.iopaths[0].values.size(), 3u);
  EXPECT_EQ(cell.iopaths[0].values[2].typ_val, 60u);
  ASSERT_EQ(cell.iopaths[1].directions.size(), 2u);
  EXPECT_EQ(cell.iopaths[1].directions[0].delay.typ_val, 80u);
  EXPECT_EQ(cell.iopaths[1].directions[0].reject.typ_val, 100u);
  EXPECT_EQ(cell.iopaths[1].directions[0].error.typ_val, 120u);

  ASSERT_EQ(cell.interconnects.size(), 2u);
  EXPECT_EQ(cell.interconnects[0].rise.typ_val, 140u);
  EXPECT_EQ(cell.interconnects[0].fall.typ_val, 160u);
  ASSERT_EQ(cell.interconnects[0].values.size(), 2u);
  EXPECT_EQ(cell.interconnects[0].values[1].typ_val, 160u);
  ASSERT_EQ(cell.interconnects[1].directions.size(), 2u);
  EXPECT_EQ(cell.interconnects[1].directions[0].reject.typ_val, 200u);

  ASSERT_EQ(cell.devices.size(), 2u);
  EXPECT_EQ(cell.devices[0].rise.typ_val, 240u);
  EXPECT_EQ(cell.devices[0].fall.typ_val, 260u);
  EXPECT_EQ(cell.devices[0].turnoff.typ_val, 280u);
  ASSERT_EQ(cell.devices[0].values.size(), 3u);
  EXPECT_EQ(cell.devices[0].values[2].typ_val, 280u);

  ASSERT_EQ(cell.pulse_limits.size(), 2u);
  EXPECT_EQ(cell.pulse_limits[0].reject.typ_val, 340u);
  EXPECT_EQ(cell.pulse_limits[0].error.typ_val, 360u);
  EXPECT_EQ(cell.pulse_limits[1].reject.typ_val, 25u);
  EXPECT_EQ(cell.pulse_limits[1].error.typ_val, 35u);
  ASSERT_EQ(cell.timing_checks.size(), 1u);
  EXPECT_EQ(cell.timing_checks[0].limit.typ_val, 380u);
  EXPECT_EQ(cell.timing_checks[0].limit2.typ_val, 400u);

  ASSERT_EQ(cell.specparams.size(), 1u);
  EXPECT_EQ(cell.specparams[0].value.typ_val, 42u);
}

SdfDelayValue ScaledTriple(SdfScaleType type) {
  SdfDelayValue v;
  v.min_val = 1;
  v.typ_val = 2;
  v.max_val = 3;
  v.max_empty = true;
  SdfScaleFactors f;
  f.min_factor = 10.0;
  f.typ_factor = 100.0;
  f.max_factor = 1000.0;
  return ApplySdfScaling(v, type, f);
}

TEST(SdfScaling, EachScaleTypeAppliesTheFactorsToItsMember) {
  const SdfDelayValue kEach = ScaledTriple(SdfScaleType::kFromMtm);
  EXPECT_EQ(kEach.min_val, 10u);
  EXPECT_EQ(kEach.typ_val, 200u);
  EXPECT_EQ(kEach.max_val, 3000u);
  EXPECT_FALSE(kEach.typ_empty);
  EXPECT_TRUE(kEach.max_empty);
  const SdfDelayValue kFromMin = ScaledTriple(SdfScaleType::kFromMinimum);
  EXPECT_EQ(kFromMin.min_val, 10u);
  EXPECT_EQ(kFromMin.typ_val, 100u);
  EXPECT_EQ(kFromMin.max_val, 1000u);
  EXPECT_FALSE(kFromMin.max_empty);
  const SdfDelayValue kFromTyp = ScaledTriple(SdfScaleType::kFromTypical);
  EXPECT_EQ(kFromTyp.min_val, 20u);
  EXPECT_EQ(kFromTyp.typ_val, 200u);
  EXPECT_EQ(kFromTyp.max_val, 2000u);
  const SdfDelayValue kFromMax = ScaledTriple(SdfScaleType::kFromMaximum);
  EXPECT_EQ(kFromMax.min_val, 30u);
  EXPECT_EQ(kFromMax.typ_val, 300u);
  EXPECT_EQ(kFromMax.max_val, 3000u);
  EXPECT_TRUE(kFromMax.min_empty);
}

TEST(SdfAnnotationLog, EveryKindOfAnnotationHasItsEntry) {
  SdfFile file;
  ASSERT_TRUE(ParseSdf(kEveryEntryKind, file));
  std::ostringstream log;
  WriteSdfAnnotationLog(file, log);
  EXPECT_EQ(log.str(),
            "mix/u1: IOPATH a -> y rise=1 fall=2\n"
            "mix/u1: IOPATH b -> y rise=4 fall=4\n"
            "mix/u1: INTERCONNECT s -> d rise=7 fall=8\n"
            "mix/u1: INTERCONNECT  -> e rise=9 fall=9\n"
            "mix/u1: PATHPULSE a -> y reject=17 error=18\n"
            "mix/u1: PATHPULSE b -> y reject=25 error=35\n"
            "mix/u1: TIMINGCHECK a ref=c limit=19\n"
            "mix/u1: SPECPARAM tp value=21\n"
            "mix/u1: DEVICE y rise=12 fall=13\n"
            "mix/u1: DEVICE * rise=15 fall=16\n");
}

TEST(SdfAnnotateConfigText, AKeywordOfNoArgumentChangesNothing) {
  const SdfAnnotateConfig kConfig =
      ParseSdfAnnotateConfig("VENDOR_MODE fast\nMTM_SPEC\n");
  EXPECT_EQ(kConfig.mtm_spec, "");
  EXPECT_EQ(kConfig.scale_factors, "");
  EXPECT_EQ(kConfig.scale_type, "");
}

TEST(SdfParser, TextThatIsNoDelayfileIsRefused) {
  for (const char* text : {"", "DELAYFILE", "(VERILOG (CELL))"}) {
    SdfFile file;
    EXPECT_FALSE(ParseSdf(text, file)) << text;
  }
}

TEST(SdfParser, ConstructsAreReadWithNoSpaceBetweenThem) {
  SdfFile file;
  ASSERT_TRUE(
      ParseSdf("(DELAYFILE(CELL(CELLTYPE\"buf\")(INSTANCE u1)"
               "(DELAY(ABSOLUTE(IOPATH a y(5)(6))))"
               "(TIMINGCHECK(SETUP d(posedge clk)(7)))))",
               file));
  EXPECT_TRUE(file.unannotatable.empty());
  ASSERT_EQ(file.cells.size(), 1u);
  EXPECT_EQ(file.cells[0].cell_type, "buf");
  EXPECT_EQ(file.cells[0].instance, "u1");
  ASSERT_EQ(file.cells[0].iopaths.size(), 1u);
  EXPECT_EQ(file.cells[0].iopaths[0].dst_port, "y");
  EXPECT_EQ(file.cells[0].iopaths[0].rise.typ_val, 5u);
  EXPECT_EQ(file.cells[0].iopaths[0].fall.typ_val, 6u);
  ASSERT_EQ(file.cells[0].timing_checks.size(), 1u);
  EXPECT_EQ(file.cells[0].timing_checks[0].data_port, "d");
  EXPECT_EQ(file.cells[0].timing_checks[0].ref_port, "clk");
  EXPECT_EQ(file.cells[0].timing_checks[0].limit.typ_val, 7u);
}

TEST(SdfRealValues, AnExponentIsPartOfTheValue) {
  SdfFile file;
  ASSERT_TRUE(ParseSdf(
      "(DELAYFILE (CELL (CELLTYPE \"m\") (INSTANCE u) (DELAY (ABSOLUTE "
      "(IOPATH a y (1e1) (2E1) (3e+1) (400e-1))))))",
      file));
  ASSERT_EQ(file.cells.size(), 1u);
  ASSERT_EQ(file.cells[0].iopaths.size(), 1u);
  const std::vector<SdfDelayValue>& values = file.cells[0].iopaths[0].values;
  ASSERT_EQ(values.size(), 4u);
  EXPECT_EQ(values[0].typ_val, 10u);
  EXPECT_EQ(values[1].typ_val, 20u);
  EXPECT_EQ(values[2].typ_val, 30u);
  EXPECT_EQ(values[3].typ_val, 40u);
}

struct SdfPiece {
  const char* text;
  bool is_entry;
};

const SdfPiece kPiecesInLogOrder[] = {
    {"(DELAYFILE (SDFVERSION \"3.0\") (DESIGN \"d\") (VOLTAGE 5.0:5.0:5.0)"
     " (TIMESCALE 1 ns) (CELL (CELLTYPE \"mix\") (INSTANCE u1)"
     " (DELAY (ABSOLUTE ",
     false},
    {"(IOPATH (negedge c) b[3:2] (RETAIN (1)) (1) (2) (3e1)) ", true},
    {"(COND mode (IOPATH a y ((4) (5) (6)) ((-7:8:9)))) ", true},
    {"(CONDELSE (IOPATH a y (10))) ", true},
    {"(INTERCONNECT s d (11) (12)) ", true},
    {"(PORT e ((13) (14) (15))) ", true},
    {"(PATHPULSE a y (16) (17)) ", true},
    {")) (TIMINGCHECK ", false},
    {"(SETUPHOLD (COND mode d) (posedge c) (18) (-19)) ", true},
    {"(WIDTH (COND en (negedge c)) (20)) ", true},
    {") (LABEL (ABSOLUTE ", false},
    {"(tp 21) ", true},
    {"(tq (22)) ", true},
    {")) (DELAY (ABSOLUTE ", false},
    {"(DEVICE y (23) (24)) ", true},
    {"(DEVICE (25)) ", true},
    {"))))", false},
};

const char* const kLogOfThePieces[] = {
    "mix/u1: IOPATH c -> b[3:2] rise=1 fall=2\n",
    "mix/u1: IOPATH a -> y rise=4 fall=8\n",
    "mix/u1: IOPATH a -> y rise=10 fall=0\n",
    "mix/u1: INTERCONNECT s -> d rise=11 fall=12\n",
    "mix/u1: INTERCONNECT  -> e rise=13 fall=0\n",
    "mix/u1: PATHPULSE a -> y reject=16 error=17\n",
    "mix/u1: TIMINGCHECK d ref=c limit=18\n",
    "mix/u1: TIMINGCHECK  ref=c limit=20\n",
    "mix/u1: SPECPARAM tp value=21\n",
    "mix/u1: SPECPARAM tq value=22\n",
    "mix/u1: DEVICE y rise=23 fall=24\n",
    "mix/u1: DEVICE * rise=25 fall=0\n",
};

TEST(SdfAnnotationLog, TextEndingAnywhereKeepsTheEntriesClosedBeforeIt) {
  std::string text;
  std::vector<std::size_t> ends;
  for (const SdfPiece& piece : kPiecesInLogOrder) {
    text += piece.text;
    if (piece.is_entry) ends.push_back(text.size());
  }
  ASSERT_EQ(ends.size(), std::size(kLogOfThePieces));
  const std::size_t kKeywordEnd = std::string_view("(DELAYFILE").size();

  std::string closed;
  std::size_t entries = 0;
  for (std::size_t cut = 0; cut <= text.size(); ++cut) {
    if (entries < ends.size() && ends[entries] == cut) {
      closed += kLogOfThePieces[entries++];
    }
    SdfFile file;
    const bool kRead = ParseSdf(std::string_view(text).substr(0, cut), file);
    ASSERT_EQ(kRead, cut >= kKeywordEnd) << text.substr(0, cut);
    std::ostringstream log;
    WriteSdfAnnotationLog(file, log);
    ASSERT_TRUE(log.str().starts_with(closed)) << text.substr(0, cut) << "\n"
                                               << log.str();
    if (cut == text.size()) {
      EXPECT_EQ(log.str(), closed);
    }
  }
  EXPECT_EQ(entries, ends.size());
}

}  // namespace
