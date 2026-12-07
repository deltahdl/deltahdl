#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_assoc.h"
#include "simulator/lowerer.h"

using namespace delta;

namespace {

TEST(StringIndexAssocArraySimulation, LexicographicOrdering) {
  RunAndExpectStringKeys(
      "module t;\n"
      "  int aa[string];\n"
      "  initial begin\n"
      "    aa[\"cherry\"] = 3;\n"
      "    aa[\"apple\"] = 1;\n"
      "    aa[\"banana\"] = 2;\n"
      "  end\n"
      "endmodule\n",
      "aa", {"apple", "banana", "cherry"});
}

TEST(StringIndexAssocArraySimulation, OrderingWithEmptyAndPrefixKeys) {
  RunAndExpectStringKeys(
      "module t;\n"
      "  int aa[string];\n"
      "  initial begin\n"
      "    aa[\"ab\"] = 2;\n"
      "    aa[\"b\"] = 3;\n"
      "    aa[\"\"] = 0;\n"
      "    aa[\"a\"] = 1;\n"
      "  end\n"
      "endmodule\n",
      "aa", {"", "a", "ab", "b"});
}

TEST(StringIndexAssocArraySimulation, EndToEndMultipleKeys) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int aa[string];\n"
      "  int result;\n"
      "  initial begin\n"
      "    aa[\"a\"] = 10;\n"
      "    aa[\"b\"] = 20;\n"
      "    aa[\"c\"] = 30;\n"
      "    result = aa[\"b\"];\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_EQ(f.ctx.FindVariable("result")->value.ToUint64(), 20u);
}

TEST(StringIndexAssocArraySimulation, EndToEndOverwrite) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int aa[string];\n"
      "  int result;\n"
      "  initial begin\n"
      "    aa[\"k\"] = 100;\n"
      "    aa[\"k\"] = 999;\n"
      "    result = aa[\"k\"];\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_EQ(f.ctx.FindVariable("result")->value.ToUint64(), 999u);
}

TEST(StringIndexAssocArraySimulation, EndToEndStringVariableIndex) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int aa[string];\n"
      "  string s;\n"
      "  int result;\n"
      "  initial begin\n"
      "    s = \"gamma\";\n"
      "    aa[s] = 42;\n"
      "    result = aa[s];\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_EQ(f.ctx.FindVariable("result")->value.ToUint64(), 42u);
}

TEST(StringIndexAssocArraySimulation, EndToEndEmptyStringIndex) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int aa[string];\n"
      "  int result;\n"
      "  initial begin\n"
      "    aa[\"\"] = 7;\n"
      "    result = aa[\"\"];\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_EQ(f.ctx.FindVariable("result")->value.ToUint64(), 7u);
}

std::string StringTypedefIndexReads(std::string_view arrays,
                                    std::string_view types) {
  return std::format(
      "  {1}s_t sk; int r; string f, n;\n"
      "  initial begin\n"
      "    {0}vs[\"xabcd\"] = 1; {0}vs[\"yabcd\"] = 2; {0}vs[\"\"] = 3;\n"
      "    r = {0}vs.first(sk); f = sk;\n"
      "    r = {0}vs.next(sk); n = sk;\n"
      "    $display(\"%0d %0d |%s| %s %0d\", {0}vs.num(), {0}vs[\"yabcd\"],\n"
      "        f, n, {0}vs.exists(\"xabcd\"));\n"
      "  end\n",
      arrays, types);
}

TEST(StringIndexAssocArraySimulation,
     ATypedefOfStringKeysByTheWholeStringWhereverTheArrayIsDeclared) {
  constexpr std::string_view kType = "  typedef string s_t;\n";
  constexpr std::string_view kArray = "  int vs [s_t];\n";
  const std::string kPlaces[] = {
      std::format("package pk;\n{}{}endpackage\nmodule t;\n{}endmodule\n",
                  kType, kArray, StringTypedefIndexReads("pk::", "pk::")),
      std::format("package pk;\n{}{}endpackage\nmodule t;\n  import pk::*;\n"
                  "{}endmodule\n",
                  kType, kArray, StringTypedefIndexReads("", "")),
      std::format("{}{}module t;\n{}endmodule\n", kType, kArray,
                  StringTypedefIndexReads("", "")),
      std::format("module t;\n{}{}{}endmodule\n", kType, kArray,
                  StringTypedefIndexReads("", "")),
      std::format("module t;\n{}  class C;\n{}  endclass\n  C c = new;\n"
                  "{}endmodule\n",
                  kType, kArray, StringTypedefIndexReads("c.", "")),
      std::format("module t;\n{}  task automatic run();\n{}"
                  "    s_t sk; int r; string f, n;\n"
                  "    vs[\"xabcd\"] = 1; vs[\"yabcd\"] = 2; vs[\"\"] = 3;\n"
                  "    r = vs.first(sk); f = sk;\n"
                  "    r = vs.next(sk); n = sk;\n"
                  "    $display(\"%0d %0d |%s| %s %0d\", vs.num(), "
                  "vs[\"yabcd\"],\n"
                  "        f, n, vs.exists(\"xabcd\"));\n"
                  "  endtask\n  initial run();\nendmodule\n",
                  kType, kArray),
      std::format("module t;\n{}  int vs [string];\n{}endmodule\n", kType,
                  StringTypedefIndexReads("", "")),
  };
  for (const std::string& src : kPlaces) {
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f), "3 2 || xabcd 1\n") << src;
    EXPECT_FALSE(f.has_errors) << src;
  }
}

}  // namespace
