#include <string_view>

#include "simulator/sdf_annotate_internal.h"
#include "simulator/sdf_parser.h"

namespace delta {

void AnnotateSdfIopathEntry(const SdfIopath& io, std::string_view inst_prefix,
                            SpecifyManager& mgr, SdfMtm mtm,
                            SdfAnnotationResult& result);
void AnnotateSdfPulseLimitEntry(const SdfPulseLimit& pl,
                                std::string_view inst_prefix,
                                SpecifyManager& mgr, SdfMtm mtm,
                                SdfAnnotationResult& result);
void AnnotateSdfInterconnectEntry(const SdfInterconnect& ic,
                                  const SdfCellSource& src, SpecifyManager& mgr,
                                  SdfMtm mtm, SdfAnnotationResult& result);
void AnnotateSdfDeviceEntry(const SdfDevice& dev, std::string_view inst_prefix,
                            SpecifyManager& mgr, SdfMtm mtm,
                            SdfAnnotationResult& result);
void AnnotateSdfSpecparamEntry(const SdfSpecparam& sp,
                               std::string_view inst_prefix,
                               SpecifyManager& mgr, SdfMtm mtm,
                               SdfAnnotationResult& result);
void AnnotateSdfTimingCheckEntry(const SdfTimingCheck& tc,
                                 std::string_view inst_prefix,
                                 SpecifyManager& mgr, SdfMtm mtm,
                                 SdfAnnotationResult& result);

namespace {

void AnnotateSdfCellEntry(const SdfCellSource& src,
                          const SdfCellEntryRef& entry, SpecifyManager& mgr,
                          SdfMtm mtm, SdfAnnotationResult& result) {
  const SdfCell& cell = src.cell;
  switch (entry.kind) {
    case SdfCellEntryKind::kIopath:
      AnnotateSdfIopathEntry(cell.iopaths[entry.index], src.inst_prefix, mgr,
                             mtm, result);
      break;
    case SdfCellEntryKind::kPulseLimit:
      AnnotateSdfPulseLimitEntry(cell.pulse_limits[entry.index],
                                 src.inst_prefix, mgr, mtm, result);
      break;
    case SdfCellEntryKind::kInterconnect:
      AnnotateSdfInterconnectEntry(cell.interconnects[entry.index], src, mgr,
                                   mtm, result);
      break;
    case SdfCellEntryKind::kDevice:
      AnnotateSdfDeviceEntry(cell.devices[entry.index], src.inst_prefix, mgr,
                             mtm, result);
      break;
    case SdfCellEntryKind::kSpecparam:
      AnnotateSdfSpecparamEntry(cell.specparams[entry.index], src.inst_prefix,
                                mgr, mtm, result);
      break;
    default:
      AnnotateSdfTimingCheckEntry(cell.timing_checks[entry.index],
                                  src.inst_prefix, mgr, mtm, result);
      break;
  }
}

void AnnotateSdfCell(const SdfCellSource& src, SpecifyManager& mgr, SdfMtm mtm,
                     SdfAnnotationResult& result) {
  for (const auto& entry : src.cell.entry_order) {
    AnnotateSdfCellEntry(src, entry, mgr, mtm, result);
  }
}

}  // namespace

SdfAnnotationResult AnnotateSdfToManager(const SdfFile& file,
                                         SpecifyManager& mgr, SdfMtm mtm) {
  SdfAnnotationResult result;

  for (const auto& kw : file.unannotatable) {
    result.warnings.push_back("SDF annotator: unable to annotate " + kw +
                              " construct");
  }

  for (const auto& cell : file.cells) {
    AnnotateSdfCell({cell, file, cell.inst_prefix}, mgr, mtm, result);
  }
  return result;
}

bool ParseSdfMtmKeyword(std::string_view text, SdfMtmKeyword& out) {
  if (text == "MAXIMUM") {
    out = SdfMtmKeyword::kMaximum;
    return true;
  }
  if (text == "MINIMUM") {
    out = SdfMtmKeyword::kMinimum;
    return true;
  }
  if (text == "TYPICAL") {
    out = SdfMtmKeyword::kTypical;
    return true;
  }
  if (text == "TOOL_CONTROL") {
    out = SdfMtmKeyword::kToolControl;
    return true;
  }
  return false;
}

}  // namespace delta
