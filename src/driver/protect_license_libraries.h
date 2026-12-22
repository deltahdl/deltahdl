#pragma once

#include <vector>

#include "common/diagnostic.h"
#include "preprocessor/protect_license.h"

namespace delta {

class ProtectLicenseLibraries {
 public:
  ProtectLicenseLibraries() = default;
  ProtectLicenseLibraries(const ProtectLicenseLibraries&) = delete;
  ProtectLicenseLibraries& operator=(const ProtectLicenseLibraries&) = delete;
  ProtectLicenseLibraries(ProtectLicenseLibraries&&) = delete;
  ProtectLicenseLibraries& operator=(ProtectLicenseLibraries&&) = delete;
  ~ProtectLicenseLibraries();

  ProtectLicenseAnswer Ask(const ProtectLicense& license);

  ProtectLicenseAsk Asker();

  void Release();

 private:
  std::vector<void (*)()> exits_;
};

bool RuntimeLicensesGranted(const std::vector<ProtectRuntimeLicense>& licenses,
                            const ProtectLicenseAsk& ask, DiagEngine& diag);

}  // namespace delta
