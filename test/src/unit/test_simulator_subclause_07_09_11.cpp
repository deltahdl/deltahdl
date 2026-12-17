#include <gtest/gtest.h>

#include <cstddef>
#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_net_body_places.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"
#include "simulator/lowerer.h"

using namespace delta;

namespace {

TEST(AssocLiteral, DeclLiteralStringKeysSeedsEntries) {
  auto v = RunAndGet(
      "module t;\n"
      "  integer tab[string] = '{\"Peter\":20, \"Paul\":22, \"Mary\":23, "
      "default:-1};\n"
      "  int result;\n"
      "  initial result = tab[\"Peter\"];\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 20u);
}

TEST(AssocLiteral, DeclLiteralIntKeysSeedsEntries) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int] = '{3:30, 7:70};\n"
      "  int result;\n"
      "  initial result = aa[7];\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 70u);
}

TEST(AssocLiteral, DeclLiteralValueFromParameter) {
  auto v = RunAndGet(
      "module t;\n"
      "  parameter integer P = 22;\n"
      "  integer tab[string] = '{\"x\":P, default:-1};\n"
      "  int result;\n"
      "  initial result = tab[\"x\"];\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 22u);
}

TEST(AssocLiteral, DeclLiteralValueFromLocalparam) {
  auto v = RunAndGet(
      "module t;\n"
      "  localparam int Q = 33;\n"
      "  int aa[int] = '{5:Q};\n"
      "  int result;\n"
      "  initial result = aa[5];\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 33u);
}

TEST(AssocLiteral, RuntimeLiteralReplacesWholeContents) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int];\n"
      "  int result;\n"
      "  initial begin\n"
      "    aa[1] = 10;\n"
      "    aa[2] = 20;\n"
      "    aa = '{5:50, 6:60};\n"
      "    result = aa.num();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 2u);
}

TEST(AssocLiteral, RuntimeLiteralDropsPriorEntries) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int];\n"
      "  int result;\n"
      "  initial begin\n"
      "    aa[1] = 10;\n"
      "    aa = '{5:50, 6:60};\n"
      "    result = aa[1];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0u);
}

TEST(AssocLiteral, RuntimeLiteralEstablishesNewEntry) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int];\n"
      "  int result;\n"
      "  initial begin\n"
      "    aa[1] = 10;\n"
      "    aa = '{5:50, 6:60};\n"
      "    result = aa[6];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 60u);
}

TEST(AssocLiteral, RuntimeLiteralStringKeyedReplaces) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[string];\n"
      "  int result;\n"
      "  initial begin\n"
      "    aa[\"old\"] = 1;\n"
      "    aa = '{\"x\":5, \"y\":9};\n"
      "    result = aa[\"y\"] + aa.num();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 11u);
}

TEST(AssocLiteral, RuntimeLiteralDefaultGovernsMissingRead) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int];\n"
      "  int result;\n"
      "  initial begin\n"
      "    aa = '{5:50, default:77};\n"
      "    result = aa[999];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 77u);
}

TEST(AssocLiteral, DeclDefaultOnlyReturnsDefaultOnMissingRead) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int] = '{default:99};\n"
      "  int result;\n"
      "  initial result = aa[7];\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 99u);
}

TEST(AssocLiteral, DefaultReadIntKeyIssuesNoWarning) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int aa[int] = '{1:10, default:77};\n"
      "  int result;\n"
      "  initial result = aa[999];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  f.ctx.RunFinalBlocks();
  auto* var = f.ctx.FindVariable("result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 77u);
  EXPECT_EQ(WarningCount(f.diag), 0u);
}

TEST(AssocLiteral, DefaultReadStringKeyIssuesNoWarning) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int aa[string] = '{\"a\":10, default:55};\n"
      "  int result;\n"
      "  initial result = aa[\"missing\"];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  f.ctx.RunFinalBlocks();
  auto* var = f.ctx.FindVariable("result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 55u);
  EXPECT_EQ(WarningCount(f.diag), 0u);
}

TEST(AssocLiteral, MissingReadNoDefaultIntKeyReturnsZero) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int] = '{1:10};\n"
      "  int result;\n"
      "  initial result = aa[999];\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0u);
}

TEST(AssocLiteral, MissingReadNoDefaultStringKeyReturnsZero) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[string] = '{\"a\":1};\n"
      "  int result;\n"
      "  initial result = aa[\"b\"];\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0u);
}

TEST(AssocLiteral, MissingReadNoDefault4StateReturnsX) {
  auto v = RunAndGet(
      "module t;\n"
      "  integer aa[int] = '{1:10};\n"
      "  int result;\n"
      "  initial result = $isunknown(aa[999]);\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 1u);
}

TEST(AssocLiteral, DefaultDoesNotAffectNum) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int] = '{1:10, 2:20, default:99};\n"
      "  int result;\n"
      "  initial result = aa.num();\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 2u);
}

TEST(AssocLiteral, DefaultDoesNotAffectSize) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int] = '{5:50, default:0};\n"
      "  int result;\n"
      "  initial result = aa.size();\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 1u);
}

TEST(AssocLiteral, DefaultDoesNotAffectExistsMissing) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int] = '{1:10, default:99};\n"
      "  int result;\n"
      "  initial result = aa.exists(999);\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0u);
}

TEST(AssocLiteral, DefaultDoesNotAffectFirst) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int] = '{10:1, 20:2, default:99};\n"
      "  int k;\n"
      "  int d;\n"
      "  int result;\n"
      "  initial begin\n"
      "    d = aa.first(k);\n"
      "    result = k;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 10u);
}

TEST(AssocLiteral, DefaultDoesNotAffectLast) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int] = '{10:1, 20:2, default:99};\n"
      "  int k;\n"
      "  int d;\n"
      "  int result;\n"
      "  initial begin\n"
      "    d = aa.last(k);\n"
      "    result = k;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 20u);
}

TEST(AssocLiteral, DefaultDoesNotAffectNext) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int] = '{10:1, 20:2, default:99};\n"
      "  int k;\n"
      "  int d;\n"
      "  int result;\n"
      "  initial begin\n"
      "    d = aa.first(k);\n"
      "    d = aa.next(k);\n"
      "    result = k;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 20u);
}

TEST(AssocLiteral, DefaultDoesNotAffectPrev) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int] = '{10:1, 20:2, default:99};\n"
      "  int k;\n"
      "  int d;\n"
      "  int result;\n"
      "  initial begin\n"
      "    d = aa.last(k);\n"
      "    d = aa.prev(k);\n"
      "    result = k;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 10u);
}

TEST(AssocLiteral, DefaultDoesNotAffectDelete) {
  auto v = RunAndGet(
      "module t;\n"
      "  int aa[int] = '{10:1, 20:2, default:99};\n"
      "  int result;\n"
      "  initial begin\n"
      "    aa.delete(10);\n"
      "    result = aa.num();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 1u);
}

constexpr std::string_view kPairType = "  typedef int pair_t [2];\n";

constexpr std::string_view kArrayValuedLiterals =
    "  int af [int][2] = '{3: '{1, 2}, default: pair_t'{4, 5}};\n"
    "  logic [3:0] lf [string][1:0] = '{\"a\": '{4'h3, 4'h1}};\n"
    "  int aq [int][$] = '{1: '{6, 7, 8}};\n"
    "  int ad [string][] = '{\"x\": '{9}};\n";

constexpr std::string_view kArrayValuedLiteralsPrinted =
    "1 2 1 5 3 1 3 8 0 9 1\n";

std::string ArrayValuedLiteralReads(std::string_view prefix) {
  return std::format(
      "  initial $display(\"%0d %0d %0d %0d %h %h %0d %0d %0d %0d %0d\",\n"
      "      {0}af.num(), {0}af[3][1], {0}af[3][0], {0}af[9][1],\n"
      "      {0}lf[\"a\"][1], {0}lf[\"a\"][0], {0}aq[1].size(), {0}aq[1][2],\n"
      "      {0}aq[5].size(), {0}ad[\"x\"][0], {0}ad[\"x\"].size());\n",
      prefix);
}

TEST(AssocLiteral, ArrayValuedEntriesOfADeclarationLiteralFillTheirElements) {
  ExpectPrintedInEveryNetBodyPlace(
      kPairType,
      std::format("{}{}", kArrayValuedLiterals, ArrayValuedLiteralReads("")),
      kArrayValuedLiteralsPrinted);
  const std::string kScopes[] = {
      std::format("package pk;\n{}{}endpackage\nmodule t;\n{}endmodule\n",
                  kPairType, kArrayValuedLiterals,
                  ArrayValuedLiteralReads("pk::")),
      std::format("{}{}module t;\n{}endmodule\n", kPairType,
                  kArrayValuedLiterals, ArrayValuedLiteralReads("")),
  };
  for (const std::string& src : kScopes) {
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f), kArrayValuedLiteralsPrinted) << src;
    EXPECT_FALSE(f.has_errors) << src;
  }
}

TEST(AssocLiteral, ArrayValuedEntriesOfAnAssignedLiteralFillTheirElements) {
  ExpectPrintedInEveryNetBodyPlace(
      kPairType,
      "  int af [int][2];\n"
      "  logic [3:0] lf [string][1:0];\n"
      "  int aq [int][$];\n"
      "  int ad [string][];\n"
      "  initial begin\n"
      "    af = '{9: '{7, 7}};\n"
      "    af = '{3: '{1, 2}, default: pair_t'{4, 5}};\n"
      "    lf = '{\"a\": '{4'h3, 4'h1}};\n"
      "    aq = '{1: '{6, 7, 8}};\n"
      "    ad = '{\"x\": '{9}};\n"
      "    $display(\"%0d %0d %0d %0d %h %h %0d %0d %0d %0d %0d\",\n"
      "        af.num(), af[3][1], af[3][0], af[9][1], lf[\"a\"][1],\n"
      "        lf[\"a\"][0], aq[1].size(), aq[1][2], aq[5].size(),\n"
      "        ad[\"x\"][0], ad[\"x\"].size());\n"
      "  end\n",
      kArrayValuedLiteralsPrinted);
}

constexpr std::string_view kIntsType = "  typedef int ints_t [$];\n";

constexpr std::string_view kBlockQueueLiterals =
    "    automatic int aq [int][$] = '{1: '{6, 7, 8}, default: ints_t'{5}};\n"
    "    automatic int ad [string][] = '{\"x\": '{9}};\n"
    "    int bq [int][$];\n"
    "    bq = '{2: '{3, 4}};\n"
    "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", aq.num(),\n"
    "        aq[1].size(), aq[1][2], aq[4].size(), aq[4][0], ad[\"x\"][0],\n"
    "        bq[2].size(), bq[2][1]);\n";

TEST(AssocLiteral, ArrayValuedEntriesFillTheElementsOfABlocksArrays) {
  const std::string kPlaces[] = {
      std::format("module t;\n{}  initial begin\n{}  end\nendmodule\n",
                  kIntsType, kBlockQueueLiterals),
      std::format("module t;\n{}  initial fork\n    begin\n{}    end\n"
                  "  join\nendmodule\n",
                  kIntsType, kBlockQueueLiterals),
      std::format("module t;\n{}  function automatic void show();\n{}"
                  "  endfunction\n  initial show();\nendmodule\n",
                  kIntsType, kBlockQueueLiterals),
      std::format("module t;\n{}  task automatic show();\n{}  endtask\n"
                  "  initial show();\nendmodule\n",
                  kIntsType, kBlockQueueLiterals),
  };
  for (const std::string& src : kPlaces) {
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f), "1 3 8 1 5 9 2 4\n") << src;
    EXPECT_FALSE(f.has_errors) << src;
  }
}

TEST(AssocLiteral, AnEntryAllocatedByAWriteStartsFromTheDefaultArray) {
  ExpectPrintedInEveryNetBodyPlace(
      std::format("{}{}", kPairType, kIntsType),
      "  int af [int][2] = '{default: pair_t'{4, 5}};\n"
      "  int aq [string][$] = '{default: ints_t'{1, 2}};\n"
      "  initial begin\n"
      "    af[7][0] = 3;\n"
      "    aq[\"k\"][1] = 6;\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", af[7][0], af[7][1],\n"
      "        af.num(), aq[\"k\"].size(), aq[\"k\"][0], aq[\"k\"][1],\n"
      "        aq[\"z\"][1]);\n"
      "  end\n",
      "3 5 1 2 1 6 2\n");
}

constexpr std::string_view kAssocValuedTypes =
    "  typedef bit [3:0] k_t;\n"
    "  typedef int names_t [string];\n";

constexpr std::string_view kAssocValuedLiterals =
    "  int ai [int][string] = '{1: '{\"k\": 4, \"m\": 5}, 2: '{\"k\": 6},\n"
    "                          default: names_t'{\"z\": 9}};\n"
    "  int as [string][int] = '{\"x\": '{-3: 7}};\n"
    "  int aw [int][*] = '{1: '{8'hA5: 8}};\n"
    "  int ak [int][k_t] = '{1: '{20: 9}};\n"
    "  int m [string] = '{\"p\": 3};\n"
    "  int av [int][string] = '{4: m};\n";

constexpr std::string_view kAssocValuedDeclarations =
    "  int ai [int][string];\n"
    "  int as [string][int];\n"
    "  int aw [int][*];\n"
    "  int ak [int][k_t];\n"
    "  int m [string] = '{\"p\": 3};\n"
    "  int av [int][string];\n";

constexpr std::string_view kAssocValuedAssigns =
    "    @ai = '{9: '{\"q\": 1}};\n"
    "    @ai = '{1: '{\"k\": 4, \"m\": 5}, 2: '{\"k\": 6},\n"
    "            default: @names_t'{\"z\": 9}};\n"
    "    @as = '{\"x\": '{-3: 7}};\n"
    "    @aw = '{1: '{8'hA5: 8}};\n"
    "    @ak = '{1: '{20: 9}};\n"
    "    @av = '{4: @m};\n";

constexpr std::string_view kAssocValuedReads =
    "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", @ai[1][\"k\"],\n"
    "        @ai[1][\"m\"], @ai.num(), @ai[1].num(), @ai[2].exists(\"m\"),\n"
    "        @ai[2].exists(\"z\"), @ai[2][\"k\"], @ai.exists(9));\n"
    "    $display(\"%0d %0d %0d %0d %0d %0d\", @ai[7][\"z\"], @ai[7].num(),\n"
    "        @as[\"x\"][-3], @aw[1][8'hA5], @ak[1][4], @ak[1].num());\n"
    "    @ai[8][\"q\"] = 3;\n"
    "    $display(\"%0d %0d %0d %0d\", @ai[8][\"q\"], @ai[8][\"z\"],\n"
    "        @ai[8].num(), @ai.num());\n"
    "    @ai[3] = '{\"k\": 2, default: 1};\n"
    "    @ai[2] = '{\"n\": 7};\n"
    "    $display(\"%0d %0d %0d %0d %0d\", @ai[3][\"k\"], @ai[3][\"w\"],\n"
    "        @ai[2].exists(\"k\"), @ai[2][\"n\"], @ai.num());\n"
    "    $display(\"%0d %0d\", @av[4][\"p\"], @av[4].num());\n";

constexpr std::string_view kAssocValuedPrinted =
    "4 5 2 2 0 0 6 0\n"
    "9 1 7 8 9 1\n"
    "3 9 2 3\n"
    "2 1 0 7 4\n"
    "3 1\n";

std::string AssocValuedBody(std::string_view text, std::string_view prefix) {
  std::string body(text);
  for (size_t at = body.find('@'); at != std::string::npos;
       at = body.find('@', at)) {
    body.replace(at, 1, prefix);
    at += prefix.size();
  }
  return body;
}

std::string AssocValuedInitial(bool assigned, std::string_view prefix) {
  return "  initial begin\n" +
         (assigned ? AssocValuedBody(kAssocValuedAssigns, prefix)
                   : std::string()) +
         AssocValuedBody(kAssocValuedReads, prefix) + "  end\n";
}

TEST(AssocLiteral, AssocValuedEntriesOfALiteralFillEachKeysInnerArray) {
  for (bool assigned : {false, true}) {
    SCOPED_TRACE(assigned ? "assigned" : "declared");
    const std::string kDecls =
        std::string(kAssocValuedTypes) +
        std::string(assigned ? kAssocValuedDeclarations : kAssocValuedLiterals);
    ExpectPrintedInEveryNetBodyPlace(kDecls, AssocValuedInitial(assigned, ""),
                                     kAssocValuedPrinted);
    const std::string kScopes[] = {
        "package pk;\n" + kDecls + "endpackage\nmodule t;\n" +
            AssocValuedInitial(assigned, "pk::") + "endmodule\n",
        "package pk;\n" + kDecls + "endpackage\nmodule t;\n  import pk::*;\n" +
            AssocValuedInitial(assigned, "") + "endmodule\n",
        kDecls + "module t;\n" + AssocValuedInitial(assigned, "") +
            "endmodule\n",
    };
    for (const std::string& src : kScopes) {
      SimFixture f;
      EXPECT_EQ(RunCapture(src, f), kAssocValuedPrinted) << src;
      EXPECT_FALSE(f.has_errors) << src;
    }
  }
}

TEST(AssocLiteral, AnAssocValuedParameterHoldsEachKeysInnerArray) {
  constexpr std::string_view kParams =
      "  typedef int names_t [string];\n"
      "  parameter int PI [int][string] = '{1: '{\"k\": 4, \"m\": 5},\n"
      "                                    default: names_t'{\"z\": 9}};\n"
      "  parameter int PS [string][int] = '{\"x\": '{-3: 7}};\n";
  constexpr std::string_view kReads =
      "  initial $display(\"%0d %0d %0d %0d %0d %0d\", @PI[1][\"m\"],\n"
      "      @PI[1].num(), @PI[5][\"z\"], @PI.num(), @PS[\"x\"][-3],\n"
      "      @PI[1].exists(\"z\"));\n";
  const std::string kPlaces[] = {
      "package pk;\n" + std::string(kParams) + "endpackage\nmodule t;\n" +
          AssocValuedBody(kReads, "pk::") + "endmodule\n",
      std::string(kParams) + "module t;\n" + AssocValuedBody(kReads, "") +
          "endmodule\n",
  };
  for (const std::string& src : kPlaces) {
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f), "5 2 9 1 7 0\n") << src;
    EXPECT_FALSE(f.has_errors) << src;
  }
}

constexpr std::string_view kMapTypes =
    "  typedef int smap_t [string];\n"
    "  typedef int imap_t [int];\n"
    "  typedef int wmap_t [*];\n"
    "  typedef int nmap_t [int][string];\n";

constexpr std::string_view kTypedMapDecls =
    "  smap_t s = smap_t'{\"a\": 1, \"b\": 2};\n"
    "  int t [string] = smap_t'{\"c\": 3};\n"
    "  imap_t i = imap_t'{3: 4, -5: 6};\n"
    "  wmap_t w = wmap_t'{8'h5: 7};\n"
    "  int n [int][string] = nmap_t'{1: smap_t'{\"d\": 8}, 2: '{\"e\": 9}};\n";

constexpr std::string_view kTypedMapsPrinted = "2 1 2 1 3 2 4 6 7 2 8 9 1\n";

std::string TypedMapReads(std::string_view prefix) {
  return std::format(
      "  initial $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d "
      "%0d\",\n"
      "      {0}s.num(), {0}s[\"a\"], {0}s[\"b\"], {0}t.num(), {0}t[\"c\"],\n"
      "      {0}i.num(), {0}i[3], {0}i[-5], {0}w[8'h5], {0}n.num(),\n"
      "      {0}n[1][\"d\"], {0}n[2][\"e\"], {0}n[1].num());\n",
      prefix);
}

TEST(AssocLiteral, ATypedPatternGivenAsAWholeInitializerFillsTheArray) {
  ExpectPrintedInEveryNetBodyPlace(
      kMapTypes, std::format("{}{}", kTypedMapDecls, TypedMapReads("")),
      kTypedMapsPrinted);
  const std::string kScopes[] = {
      std::format("package pk;\n{}{}endpackage\nmodule t;\n{}endmodule\n",
                  kMapTypes, kTypedMapDecls, TypedMapReads("pk::")),
      std::format("package pk;\n{}{}endpackage\nmodule t;\n  import pk::*;\n"
                  "{}endmodule\n",
                  kMapTypes, kTypedMapDecls, TypedMapReads("")),
      std::format("{}{}module t;\n{}endmodule\n", kMapTypes, kTypedMapDecls,
                  TypedMapReads("")),
  };
  for (const std::string& src : kScopes) {
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f), kTypedMapsPrinted) << src;
    EXPECT_FALSE(f.has_errors) << src;
  }
}

TEST(AssocLiteral, AParameterGivenATypedPatternHoldsItsEntries) {
  constexpr std::string_view kParams =
      "  typedef int smap_t [string];\n"
      "  typedef int imap_t [int];\n"
      "  parameter int PS [string] = smap_t'{\"a\": 1, \"b\": 2};\n"
      "  localparam int LI [int] = imap_t'{3: 4};\n";
  constexpr std::string_view kReads =
      "  initial $display(\"%0d %0d %0d %0d\", @PS.num(), @PS[\"b\"],\n"
      "      @LI.num(), @LI[3]);\n";
  const std::string kPlaces[] = {
      "module t;\n" + std::string(kParams) + AssocValuedBody(kReads, "") +
          "endmodule\n",
      "package pk;\n" + std::string(kParams) + "endpackage\nmodule t;\n" +
          AssocValuedBody(kReads, "pk::") + "endmodule\n",
      std::string(kParams) + "module t;\n" + AssocValuedBody(kReads, "") +
          "endmodule\n",
  };
  for (const std::string& src : kPlaces) {
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f), "2 2 1 4\n") << src;
    EXPECT_FALSE(f.has_errors) << src;
  }
}

constexpr std::string_view kBlockTypedMaps =
    "    automatic smap_t a = smap_t'{\"a\": 1, \"b\": 2};\n"
    "    automatic int r [int] = imap_t'{-1: 5};\n"
    "    int s [string];\n"
    "    s = smap_t'{\"x\": 7, \"y\": 8};\n"
    "    s = smap_t'{\"c\": 3};\n"
    "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", a.num(), a[\"b\"], r[-1],\n"
    "        s.num(), s[\"c\"], s.exists(\"x\"), s.exists(\"y\"));\n";

TEST(AssocLiteral, ATypedPatternFillsABlocksArrayAndReplacesAnArraysEntries) {
  const std::string kPlaces[] = {
      std::format("module t;\n{}  initial begin\n{}  end\nendmodule\n",
                  kMapTypes, kBlockTypedMaps),
      std::format("module t;\n{}  initial fork\n    begin\n{}    end\n"
                  "  join\nendmodule\n",
                  kMapTypes, kBlockTypedMaps),
      std::format("module t;\n{}  function automatic void show();\n{}"
                  "  endfunction\n  initial show();\nendmodule\n",
                  kMapTypes, kBlockTypedMaps),
      std::format("module t;\n{}  task automatic show();\n{}  endtask\n"
                  "  initial show();\nendmodule\n",
                  kMapTypes, kBlockTypedMaps),
  };
  for (const std::string& src : kPlaces) {
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f), "2 2 5 1 3 0 0\n") << src;
    EXPECT_FALSE(f.has_errors) << src;
  }
}

TEST(AssocLiteral, ATypedPatternNamedThroughAPackageFillsTheArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  typedef int smap_t [string];\n"
                       "  int s [string];\n"
                       "endpackage\n"
                       "module t;\n"
                       "  int m [string] = pk::smap_t'{\"f\": 5, \"g\": 6};\n"
                       "  initial begin\n"
                       "    pk::s = pk::smap_t'{\"z\": 4};\n"
                       "    $display(\"%0d %0d %0d %0d\", m.num(), m[\"g\"],\n"
                       "        pk::s.num(), pk::s[\"z\"]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 6 1 4\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(AssocLiteral, ALiteralReplacesTheEntriesOfAClassProperty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class C;\n"
                 "    int a [string];\n"
                 "    static int s [int];\n"
                 "    function void put(); a = '{\"m\": 3, default: 8}; "
                 "endfunction\n"
                 "  endclass\n"
                 "  C h, g;\n"
                 "  int ma [string];\n"
                 "  initial begin\n"
                 "    h = new; g = new;\n"
                 "    h.a[\"old\"] = 5;\n"
                 "    h.a = '{\"x\": 1, \"y\": 2};\n"
                 "    g.put();\n"
                 "    C::s = '{4: 40};\n"
                 "    h.s = '{6: 60, 7: 70};\n"
                 "    ma = '{\"x\": 1};\n"
                 "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d\", "
                 "h.a.num(), h.a[\"y\"], h.a.exists(\"old\"), g.a.num(), "
                 "g.a[\"m\"], g.a[\"q\"], C::s.num(), g.s[7], ma.num());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 2 0 1 3 8 2 70 1\n");
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
