#pragma once

#include "common/types.h"

namespace delta {

class VpiContext;

Region RegionForPliCallback(int reason);

bool IsOneShotPliCallback(int reason);

VpiContext& GetGlobalVpiContext();

class VpiContextInstallation {
 public:
  explicit VpiContextInstallation(VpiContext& ctx);
  ~VpiContextInstallation();
  VpiContextInstallation(const VpiContextInstallation&) = delete;
  VpiContextInstallation& operator=(const VpiContextInstallation&) = delete;
  VpiContextInstallation(VpiContextInstallation&&) = delete;
  VpiContextInstallation& operator=(VpiContextInstallation&&) = delete;

 private:
  VpiContext* prior_;
};

using VlogStartupRoutine = void (*)();

void InvokeVlogStartupRoutines(VlogStartupRoutine* routines);

}  // namespace delta

extern "C" delta::VlogStartupRoutine vlog_startup_routines[];
