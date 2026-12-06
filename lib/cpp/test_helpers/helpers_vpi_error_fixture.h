#pragma once

#include <gtest/gtest.h>

#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

using namespace delta;

class VpiErrorRaisingFixture : public ::testing::Test {
 protected:
  void RaiseError() {
    s_vpi_systf_data data = {};
    data.type = vpiSysTask;
    data.tfname = VpiText("missing_dollar");
    vpi_register_systf(&data);
  }

  VpiContext vpi_ctx_;
  VpiContextInstallation installed_{vpi_ctx_};
};
