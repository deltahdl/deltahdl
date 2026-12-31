#pragma once

#include <functional>
#include <string>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "preprocessor/protect_license.h"
#include "simulator/shared_library.h"

namespace delta {

struct LicenseLibraryLoader {
  std::function<SharedLibraryLoad(const std::string& file)> load =
      LoadSharedLibrary;
  std::function<void*(void* handle, const std::string& name)> symbol =
      SharedLibrarySymbol;
};

class ProtectLicenseLibraries {
 public:
  explicit ProtectLicenseLibraries(LicenseLibraryLoader loader = {})
      : loader_(std::move(loader)) {}
  ProtectLicenseLibraries(const ProtectLicenseLibraries&) = delete;
  ProtectLicenseLibraries& operator=(const ProtectLicenseLibraries&) = delete;
  ProtectLicenseLibraries(ProtectLicenseLibraries&&) = delete;
  ProtectLicenseLibraries& operator=(ProtectLicenseLibraries&&) = delete;
  ~ProtectLicenseLibraries();

  ProtectLicenseAnswer Ask(const ProtectLicense& license);

  ProtectLicenseAsk Asker();

  void Release();

 private:
  LicenseLibraryLoader loader_;
  std::vector<void (*)()> exits_;
};

bool RuntimeLicensesGranted(const std::vector<ProtectRuntimeLicense>& licenses,
                            const ProtectLicenseAsk& ask, DiagEngine& diag);

}  // namespace delta
