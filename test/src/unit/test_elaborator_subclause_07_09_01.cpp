#include <gtest/gtest.h>

#include "fixture_elaborator.h"

using namespace delta;

namespace {

TEST(BuiltinMethodElaboration, AssocArrayNumOk) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  int assoc [string];\n"
             "  int n;\n"
             "  initial n = assoc.num();\n"
             "endmodule\n"));
}

TEST(BuiltinMethodElaboration, AssocArraySizeOk) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  int assoc [string];\n"
             "  int n;\n"
             "  initial n = assoc.size();\n"
             "endmodule\n"));
}

TEST(BuiltinMethodElaboration,
     NumOfAnArrayIndexedByANestedClassThroughATypedef) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  class C;\n"
             "    int p;\n"
             "    class K; endclass\n"
             "    class L; endclass\n"
             "  endclass\n"
             "  typedef C ct;\n"
             "  int aa[ct::L];\n"
             "  int n;\n"
             "  initial n = aa.num();\n"
             "endmodule\n"));
}

}  // namespace
