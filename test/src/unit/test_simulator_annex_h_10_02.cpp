#include <gtest/gtest.h>

#include <cstdint>

#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/svdpi.h"

using namespace delta;

namespace {

struct Pair {
  int x;
  int y;
};

int g_exported_sv_func_i = 0;
void ExportedSvFunc(int i, int* o) {
  g_exported_sv_func_i = i;
  for (int k = 0; k < 8; ++k) o[k] = i + k;
}

int g_tab_last = 0;

void F1(int i1, const Pair* i2, svLogicVecVal* o3) {
  int tab[8] = {0};
  o3[0].aval = static_cast<uint32_t>(i2->x);
  o3[0].bval = 0;
  o3[1].aval = static_cast<uint32_t>(i2->y);
  o3[1].bval = 0;
  ExportedSvFunc(i1, tab);
  g_tab_last = tab[7];
}

TEST(DpiPackedArrayExample, TheWideLogicOutputIsTwoChunks) {
  EXPECT_EQ(DpiCanonicalWordCount(64), 2u);
  EXPECT_EQ(SV_PACKED_DATA_NELEMS(64), 2);
}

TEST(DpiPackedArrayExample, F1FillsTheOutputFromThePairAndCallsTheExport) {
  const Pair kPair = {7, 9};
  svLogicVecVal o3[SV_PACKED_DATA_NELEMS(64)] = {};
  F1(3, &kPair, o3);
  EXPECT_EQ(o3[0].aval, 7u);
  EXPECT_EQ(o3[0].bval, 0u);
  EXPECT_EQ(o3[1].aval, 9u);
  EXPECT_EQ(o3[1].bval, 0u);
  const DpiArgValue kReceived =
      DpiArgValue::FromLogicVecWords({SvLogicVecVal{o3[0].aval, o3[0].bval},
                                      SvLogicVecVal{o3[1].aval, o3[1].bval}},
                                     64, DataTypeKind::kLogic);
  EXPECT_EQ(kReceived.AsLogicVecWords()[0].aval, 7u);
  EXPECT_EQ(kReceived.AsLogicVecWords()[1].aval, 9u);
  EXPECT_EQ(kReceived.VecWidth(), 64u);
  EXPECT_EQ(g_exported_sv_func_i, 3);
  EXPECT_EQ(g_tab_last, 10);
}

}  // namespace
