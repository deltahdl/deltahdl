#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "parser/ast_specify.h"
#include "simulator/sdf_annotate_internal.h"
#include "simulator/sdf_parser.h"
#include "simulator/specify.h"
#include "simulator/specify_sdf.h"

namespace delta {

namespace {

SdfTcAnnotation SdfTcAnnotationNaming(const SdfTimingCheck& tc,
                                      TimingCheckKind kind) {
  SdfTcAnnotation a;
  a.kind = kind;
  SplitSdfPortSelect(tc.ref_port, a.ref_signal, a.ref_select);
  a.ref_edge = tc.ref_edge;
  a.ref_edge_descriptors = tc.ref_edge_descriptors;
  SplitSdfPortSelect(tc.data_port, a.data_signal, a.data_select);
  a.data_edge = tc.data_edge;
  a.data_edge_descriptors = tc.data_edge_descriptors;
  a.condition = tc.condition;
  a.ref_condition = tc.ref_condition;
  a.data_condition = tc.data_condition;
  return a;
}

struct SdfTcValue {
  int64_t value = 0;
  bool written = false;
};

void SetFromSdf(bool& set, int64_t& field, SdfTcValue v) {
  if (!v.written) return;
  set = true;
  field = v.value;
}

void SetSdfTcValues(SdfTcAnnotation& a, SdfTcValue first, SdfTcValue second) {
  if (a.kind == TimingCheckKind::kNochange) {
    SetFromSdf(a.set_start_edge_offset, a.start_edge_offset, first);
    SetFromSdf(a.set_end_edge_offset, a.end_edge_offset, second);
    return;
  }
  SetFromSdf(a.set_limit, a.limit, first);
  SetFromSdf(a.set_limit2, a.limit2, second);
}

enum class SdfTcSource : uint8_t { kNone, kV1, kV2 };

struct SdfTcTarget {
  SdfCheckType written;
  TimingCheckKind annotated;
  SdfTcSource first;
  SdfTcSource second;
};

constexpr SdfTcTarget kSdfTcTargets[] = {
    {SdfCheckType::kSetup, TimingCheckKind::kSetup, SdfTcSource::kV1,
     SdfTcSource::kNone},
    {SdfCheckType::kSetup, TimingCheckKind::kSetuphold, SdfTcSource::kV1,
     SdfTcSource::kNone},
    {SdfCheckType::kHold, TimingCheckKind::kHold, SdfTcSource::kV1,
     SdfTcSource::kNone},
    {SdfCheckType::kHold, TimingCheckKind::kSetuphold, SdfTcSource::kNone,
     SdfTcSource::kV1},
    {SdfCheckType::kSetuphold, TimingCheckKind::kSetup, SdfTcSource::kV1,
     SdfTcSource::kNone},
    {SdfCheckType::kSetuphold, TimingCheckKind::kHold, SdfTcSource::kV2,
     SdfTcSource::kNone},
    {SdfCheckType::kSetuphold, TimingCheckKind::kSetuphold, SdfTcSource::kV1,
     SdfTcSource::kV2},
    {SdfCheckType::kRecovery, TimingCheckKind::kRecovery, SdfTcSource::kV1,
     SdfTcSource::kNone},
    {SdfCheckType::kRecovery, TimingCheckKind::kRecrem, SdfTcSource::kV1,
     SdfTcSource::kNone},
    {SdfCheckType::kRemoval, TimingCheckKind::kRemoval, SdfTcSource::kV1,
     SdfTcSource::kNone},
    {SdfCheckType::kRemoval, TimingCheckKind::kRecrem, SdfTcSource::kNone,
     SdfTcSource::kV1},
    {SdfCheckType::kRecrem, TimingCheckKind::kRecovery, SdfTcSource::kV1,
     SdfTcSource::kNone},
    {SdfCheckType::kRecrem, TimingCheckKind::kRemoval, SdfTcSource::kV2,
     SdfTcSource::kNone},
    {SdfCheckType::kRecrem, TimingCheckKind::kRecrem, SdfTcSource::kV1,
     SdfTcSource::kV2},
    {SdfCheckType::kSkew, TimingCheckKind::kSkew, SdfTcSource::kV1,
     SdfTcSource::kNone},
    {SdfCheckType::kSkew, TimingCheckKind::kTimeskew, SdfTcSource::kV1,
     SdfTcSource::kNone},
    {SdfCheckType::kBidirectskew, TimingCheckKind::kFullskew, SdfTcSource::kV1,
     SdfTcSource::kV2},
    {SdfCheckType::kWidth, TimingCheckKind::kWidth, SdfTcSource::kV1,
     SdfTcSource::kNone},
    {SdfCheckType::kPeriod, TimingCheckKind::kPeriod, SdfTcSource::kV1,
     SdfTcSource::kNone},
    {SdfCheckType::kNochange, TimingCheckKind::kNochange, SdfTcSource::kV1,
     SdfTcSource::kV2},
};

SdfTcValue SdfTcValueFrom(const SdfTimingCheck& tc, SdfTcSource source,
                          SdfMtm mtm) {
  if (source == SdfTcSource::kNone) return {};
  const SdfDelayValue& dv = source == SdfTcSource::kV1 ? tc.limit : tc.limit2;
  return SdfTcValue{SelectSignedMtm(dv, mtm), !SdfValueHeld(dv, mtm)};
}

std::vector<SdfTcAnnotation> ExpandSdfTimingCheckTargets(
    const SdfTimingCheck& tc, SdfMtm mtm) {
  std::vector<SdfTcAnnotation> targets;
  for (const SdfTcTarget& target : kSdfTcTargets) {
    if (target.written != tc.check_type) continue;
    SdfTcAnnotation a = SdfTcAnnotationNaming(tc, target.annotated);
    SetSdfTcValues(a, SdfTcValueFrom(tc, target.first, mtm),
                   SdfTcValueFrom(tc, target.second, mtm));
    targets.push_back(std::move(a));
  }
  return targets;
}

std::string_view SdfCheckTypeName(SdfCheckType type) {
  switch (type) {
    case SdfCheckType::kSetup:
      return "SETUP";
    case SdfCheckType::kHold:
      return "HOLD";
    case SdfCheckType::kSetuphold:
      return "SETUPHOLD";
    case SdfCheckType::kRecovery:
      return "RECOVERY";
    case SdfCheckType::kRemoval:
      return "REMOVAL";
    case SdfCheckType::kRecrem:
      return "RECREM";
    case SdfCheckType::kWidth:
      return "WIDTH";
    case SdfCheckType::kPeriod:
      return "PERIOD";
    case SdfCheckType::kSkew:
      return "SKEW";
    case SdfCheckType::kBidirectskew:
      return "BIDIRECTSKEW";
    default:
      return "NOCHANGE";
  }
}

}  // namespace

void AnnotateSdfTimingCheckEntry(const SdfTimingCheck& tc,
                                 std::string_view inst_prefix,
                                 SpecifyManager& mgr, SdfMtm mtm,
                                 SdfAnnotationResult& result) {
  if (!tc.trailing_construct.empty()) {
    result.warnings.push_back("SDF annotator: unable to annotate " +
                              std::string(SdfCheckTypeName(tc.check_type)) +
                              " timing check on " + tc.ref_port + "/" +
                              tc.data_port + " carrying " +
                              tc.trailing_construct);
    return;
  }
  bool placed = false;
  for (const auto& target : ExpandSdfTimingCheckTargets(tc, mtm)) {
    if (mgr.AnnotateSdfTimingCheck(target, inst_prefix, result.warnings)) {
      placed = true;
    }
  }
  if (placed) return;
  result.warnings.push_back("SDF annotator: unable to annotate " +
                            std::string(SdfCheckTypeName(tc.check_type)) +
                            " timing check on " + tc.ref_port + "/" +
                            tc.data_port);
}

}  // namespace delta
