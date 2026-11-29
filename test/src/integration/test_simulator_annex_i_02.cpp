#include <gtest/gtest.h>

#include "helpers_c_compiler.h"

namespace {

TEST(SvdpiIncludeFileContract, TheFileAloneDefinesTheWidthTypesInCxx) {
  CompilerResult run = CompileAsCxx(R"(#include "simulator/svdpi.h"
static_assert(sizeof(uint8_t) == 1 && sizeof(uint32_t) == 4, "width");
static_assert(static_cast<uint8_t>(-1) > 0, "unsigned");
static_assert(static_cast<uint32_t>(-1) > 0, "unsigned");
)");
  EXPECT_TRUE(run.succeeded) << run.output;
}

TEST(SvdpiIncludeFileContract, TheFileAloneDefinesTheWidthTypesInC) {
  CompilerResult run = CompileAsC(R"(#include "simulator/svdpi.h"
typedef char byte_width[sizeof(uint8_t) == 1 ? 1 : -1];
typedef char word_width[sizeof(uint32_t) == 4 ? 1 : -1];
typedef char byte_unsigned[(uint8_t)-1 > 0 ? 1 : -1];
typedef char word_unsigned[(uint32_t)-1 > 0 ? 1 : -1];
)");
  EXPECT_TRUE(run.succeeded) << run.output;
}

TEST(SvdpiIncludeFileContract, NoWidthTypeIsDefinedWithoutTheFile) {
  EXPECT_FALSE(CompileAsC("uint8_t byte;\n").succeeded);
  EXPECT_FALSE(CompileAsCxx("uint32_t word;\n").succeeded);
}

TEST(SvdpiIncludeFileContract, TheFileAloneServesAProgramWrittenInC) {
  CompilerResult run = CompileAsC(R"(#include "simulator/svdpi.h"
int serves(const svOpenArrayHandle array, svScope scope);
int serves(const svOpenArrayHandle array, svScope scope) {
  svBit bit = sv_1;
  svLogic logic = sv_x;
  svBitVecVal words[SV_PACKED_DATA_NELEMS(40)];
  svLogicVecVal chunk;
  words[0] = SV_GET_UNSIGNED_BITS(0xFFu, 4);
  words[1] = (svBitVecVal)SV_MASK(3);
  chunk.aval = words[0];
  chunk.bval = words[1];
  svPutBitselBit(words, 33, bit);
  svSetScope(scope);
  return svGetBitselLogic(&chunk, 0) + svSize(array, 1) + logic + sv_0 + sv_z;
}
)");
  EXPECT_TRUE(run.succeeded) << run.output;
}

}  // namespace
