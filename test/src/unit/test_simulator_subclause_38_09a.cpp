#include <gtest/gtest.h>

#include <cstring>
#include <string>

#include "helpers_vpi_save_restore_probe.h"
#include "simulator/vpi_constants.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

struct SingleWrite {
  int id = 0;
  char* data = nullptr;
  int len = 0;
};

inline int WriteOnceCb(s_cb_data* cb) {
  auto* p = reinterpret_cast<SingleWrite*>(cb->user_data);
  vpi_put_data(p->id, p->data, p->len);
  return 0;
}

using VpiGetDataSim = VpiSaveRestoreSim;

TEST_F(VpiGetDataSim, UnknownIdReturnsZero) {
  SingleRead probe;
  probe.id = 999;
  probe.request = 4;
  DispatchWith(cbStartOfRestart, ReadOnceCb, &probe);

  EXPECT_EQ(probe.returned, 0);
  EXPECT_EQ(vpi_ctx_.LastError().level, kVpiError);
}

TEST_F(VpiGetDataSim, TheIdIsTheOneTheToolHandsBack) {
  int id = vpi_get(vpiSaveRestartID, nullptr);
  ASSERT_NE(id, 0);

  char saved[] = {'i', 'd'};
  SingleWrite write;
  write.id = id;
  write.data = saved;
  write.len = 2;
  DispatchWith(cbStartOfSave, WriteOnceCb, &write);

  SingleRead probe;
  probe.id = id;
  probe.request = 2;
  DispatchWith(cbStartOfRestart, ReadOnceCb, &probe);

  EXPECT_EQ(probe.returned, 2);
  EXPECT_EQ(0, std::memcmp(probe.buf, saved, 2));
}

int ReadRestartLocationCb(s_cb_data* cb) {
  const char* path = vpi_get_str(vpiSaveRestartLocation, nullptr);
  *reinterpret_cast<std::string*>(cb->user_data) =
      path != nullptr ? path : "(none)";
  return 0;
}

TEST_F(VpiGetDataSim, TheSaveRestartLocationIsReadableFromARestartRoutine) {
  vpi_ctx_.SetSaveRestartLocation("run.save");
  for (int reason : {cbStartOfRestart, cbEndOfRestart}) {
    std::string location;
    DispatchWith(reason, ReadRestartLocationCb, &location);
    EXPECT_EQ(location, "run.save") << reason;
  }
}

TEST_F(VpiGetDataSim, AnOverReadOfWhatASaveRoutinePutWarnsAndZeroFills) {
  const int kId = vpi_get(vpiSaveRestartID, nullptr);
  char saved[] = {'p', 'u'};
  SingleWrite write;
  write.id = kId;
  write.data = saved;
  write.len = 2;
  DispatchWith(cbEndOfSave, WriteOnceCb, &write);

  SingleRead probe;
  probe.id = kId;
  probe.request = 5;
  std::memset(probe.buf, '?', sizeof(probe.buf));
  DispatchWith(cbStartOfRestart, ReadOnceCb, &probe);

  EXPECT_EQ(probe.returned, 2);
  EXPECT_EQ(0, std::memcmp(probe.buf, "pu\0\0\0", 5));
  EXPECT_EQ(vpi_ctx_.LastError().level, kVpiWarning);
}

}  // namespace
}  // namespace delta
