#pragma once

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "helpers_diagnostic_view.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_envelope.h"
#include "preprocessor/protect_license.h"

using namespace delta;

inline constexpr std::string_view kLicenseThenEndProtected =
    "`pragma protect runtime_license=(library=\"probe.so\", entry=\"probe\", "
    "feature=\"probe\")\n"
    "`pragma protect end_protected\n";

inline constexpr std::string_view kViewportThenEnd =
    "`pragma protect viewport=(object=\"probe_m\", access=\"r\")\n"
    "`pragma protect end\n";

inline constexpr size_t kProbedEnvelopes =
    ProtectEnvelopeState::kNestedDecryptionEnvelopeLimit + 1;

struct EnvelopeDepths {
  size_t encryption = 0;
  size_t decryption = 0;
};

inline size_t LicensesRecordedIn(const Preprocessor& pp, uint32_t file_id) {
  size_t recorded = 0;
  for (const ProtectRuntimeLicense& license : pp.RuntimeLicenses()) {
    if (license.loc.file_id == file_id) ++recorded;
  }
  return recorded;
}

inline size_t ViewportsOutsideEveryEnvelopeIn(const DiagnosticView& diags,
                                              uint32_t file_id) {
  return diags.Count([file_id](const Diagnostic& d) {
    return d.severity == DiagSeverity::kError && d.loc.file_id == file_id &&
           d.subclause == "34.5.32.2";
  });
}

inline std::string EnvelopeProbe() {
  std::string probe;
  for (size_t n = 0; n < kProbedEnvelopes; ++n) {
    probe.append(kLicenseThenEndProtected);
  }
  for (size_t n = 0; n < kProbedEnvelopes; ++n) probe.append(kViewportThenEnd);
  return probe;
}

enum class SourceErrors : uint8_t { kReadByNobodyElse, kReadByTheCaller };

inline EnvelopeDepths OpenEnvelopesAfter(
    const std::string& src, const PreprocConfig& config = {},
    const std::string& path = "<test>",
    SourceErrors errors = SourceErrors::kReadByNobodyElse) {
  SourceManager mgr;
  GuardedDiagEngine diag{mgr};
  diag.Engine().SetQuiet(true);
  Preprocessor pp{mgr, diag, config};
  pp.Preprocess(mgr.AddFile(path, src));
  if (errors == SourceErrors::kReadByTheCaller) {
    diag.MarkFirst(diag.ReportCount());
  }
  diag.StartSource(diag.ReportCount());
  uint32_t probe_id = mgr.AddFile("<probe>", EnvelopeProbe());
  pp.Preprocess(probe_id);
  EnvelopeDepths open;
  open.decryption = LicensesRecordedIn(pp, probe_id);
  open.encryption =
      kProbedEnvelopes - ViewportsOutsideEveryEnvelopeIn(diag, probe_id);
  return open;
}
