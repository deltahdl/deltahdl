#include <gtest/gtest.h>

#include <cstddef>
#include <iterator>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_array_return.h"

namespace {

constexpr ReturnedArrayKind kAssocKinds[] = {
    {"ai", "[int]", "'{0:5, 1:6}", "{N}[0] = 5; {N}[1] = 6;",
     "{C}.size(), {C}.num(), {C}[1]", "2 2 6 '{0:5, 1:6}"},
    {"as", "[string]", "'{\"a\":5, \"b\":6}", "{N}[\"a\"] = 5; {N}[\"b\"] = 6;",
     "{C}.size(), {C}.num(), {C}[\"b\"]", "2 2 6 '{\"a\":5, \"b\":6}"},
};

std::string Within(std::string_view open, std::string_view qualifier,
                   std::string_view lifetime, std::string_view close) {
  return std::string(open) + ReturnTypedefs(kAssocKinds) +
         ReturnFunctions(kAssocKinds, qualifier, lifetime) + std::string(close);
}

std::string Caller(std::string_view head, std::string_view call_scope) {
  return std::string(head) + ReturnVariables(kAssocKinds) +
         "  initial begin\n" + ReturnReads(kAssocKinds, call_scope) + "  end\n";
}

constexpr std::string_view kEveryReduceAndSearch =
    "{C}.sum(), {C}.product(), {C}.and(), {C}.or(), {C}.xor(), "
    "{C}.min().sum(), {C}.max().sum(), {C}.unique().size(), "
    "{C}.find(x) with (x > 5).sum(), {C}.find_index(x) with (x > 5).sum(), "
    "{C}.find_first(x) with (x < 9).sum()";

constexpr std::string_view kQueueCounts = "23 882 2 7 5 3 7 3 20 5 7";
constexpr std::string_view kDynamicCounts = "14 96 4 6 6 4 6 2 6 1 4";
constexpr std::string_view kFixedCounts = "25 455 5 15 15 5 13 3 20 2 7";

constexpr ReturnedArrayKind kMethodKinds[] = {
    {"mq", "[$]", "'{7, 3, 6, 7}",
     "{N}.push_back(7); {N}.push_back(3); {N}.push_back(6); {N}.push_back(7);",
     kEveryReduceAndSearch, "23 882 2 7 5 3 7 3 20 5 7 '{7, 3, 6, 7}"},
    {"md", "[]", "'{4, 6, 4}",
     "{N} = new[3]; {N}[0] = 4; {N}[1] = 6; {N}[2] = 4;", kEveryReduceAndSearch,
     "14 96 4 6 6 4 6 2 6 1 4 '{4, 6, 4}"},
    {"mf", "[3]", "'{7, 5, 13}", "{N}[0] = 7; {N}[1] = 5; {N}[2] = 13;",
     kEveryReduceAndSearch, "25 455 5 15 15 5 13 3 20 2 7 '{7, 5, 13}"},
    {"ma", "[int]", "'{2:20, 5:50, 9:90}",
     "{N}[2] = 20; {N}[5] = 50; {N}[9] = 90;",
     "{C}.exists(5), {C}.exists(3), {C}.sum(), {C}.unique().size()",
     "1 0 160 3 '{2:20, 5:50, 9:90}"},
    {"ms", "[string]", "'{\"a\":5, \"b\":6}", "{N}[\"a\"] = 5; {N}[\"b\"] = 6;",
     "{C}.exists(\"b\"), {C}.exists(\"c\"), {C}.sum(), {C}.unique().size()",
     "1 0 11 2 '{\"a\":5, \"b\":6}"},
};

constexpr ReturnedArrayKind kKeyedKinds[] = {
    {"ka", "[int]", "'{2:20, 5:50, 9:90}",
     "{N}[2] = 20; {N}[5] = 50; {N}[9] = 90;", "", ""},
};

constexpr ReturnedArrayKind kKeyedStructure = {
    "ks",
    "",
    "",
    "{N}.q = '{7, 3, 6, 7}; {N}.d = '{4, 6, 4}; {N}.f = '{7, 5, 13}; "
    "{N}.a[2] = 20; {N}.a[5] = 50; {N}.a[9] = 90;",
    "",
    ""};

constexpr std::string_view kStructureWays[] = {"n", "l"};

constexpr std::string_view kKeyedTypedefs =
    "  typedef int t_ka[int];\n"
    "  typedef struct { int q[$]; int d[]; int f[3]; int a[int]; } t_ks;\n"
    "  typedef int t_ke[$];\n";

std::string KeyedFunctions(std::string_view qualifier,
                           std::string_view lifetime) {
  const std::string kHead =
      "  " + std::string(qualifier) + "function " + std::string(lifetime);
  std::string text = ReturnFunctions(kKeyedKinds, qualifier, lifetime);
  for (std::string_view way : kStructureWays) {
    const std::string kName = "ks" + std::string(way);
    text += kHead;
    text += "t_ks ";
    text += kName;
    text += "(); ";
    text += ReturnBody(kKeyedStructure, way, kName);
    text += " endfunction\n";
  }
  return text + kHead + "t_ke ke(); endfunction\n";
}

std::string KeyWalk(const std::string& call) {
  return "    r = " + call + ".first(k); $write(\"%0d %0d \", r, k);\n" +
         "    r = " + call + ".last(k); $write(\"%0d \", k);\n" +
         "    k = 2; r = " + call + ".next(k); $write(\"%0d \", k);\n" +
         "    k = 5; r = " + call + ".prev(k); $display(\"%0d\", k);\n";
}

std::string MemberSearches(const std::string& call) {
  std::string text;
  for (const char* member : {".q", ".d", ".f"}) {
    text += "    $display(\"" + ReturnReadFormat(kEveryReduceAndSearch) +
            "\", " +
            ReplaceMarker(std::string(kEveryReduceAndSearch), "{C}",
                          call + member) +
            ");\n";
  }
  return text;
}

std::string KeyedReads(std::string_view scope) {
  std::string text = "    int k, r;\n";
  for (std::string_view way : kReturnWays)
    text += KeyWalk(std::string(scope) + "ka" + std::string(way) + "()");
  for (std::string_view way : kStructureWays) {
    const std::string kStruct =
        std::string(scope) + "ks" + std::string(way) + "()";
    text += KeyWalk(kStruct + ".a") + MemberSearches(kStruct);
  }
  return text + "    $display(\"%0d\", " + std::string(scope) +
         "ke().size());\n";
}

std::string KeyedExpected() {
  std::string text;
  for (std::size_t i = 0; i < std::size(kReturnWays); ++i)
    text += "1 2 9 5 2\n";
  for (std::size_t i = 0; i < std::size(kStructureWays); ++i) {
    text += "1 2 9 5 2\n";
    for (std::string_view counts :
         {kQueueCounts, kDynamicCounts, kFixedCounts}) {
      text += std::string(counts) + " \n";
    }
  }
  return text + "0\n";
}

std::string KeyedWithin(std::string_view open, std::string_view qualifier,
                        std::string_view lifetime, std::string_view close) {
  return std::string(open) + std::string(kKeyedTypedefs) +
         KeyedFunctions(qualifier, lifetime) + std::string(close);
}

std::string KeyedCaller(std::string_view head, std::string_view call_scope) {
  return std::string(head) + "  initial begin\n" + KeyedReads(call_scope) +
         "  end\n";
}

std::string MethodsWithin(std::string_view open, std::string_view qualifier,
                          std::string_view lifetime, std::string_view close) {
  return std::string(open) + ReturnTypedefs(kMethodKinds) +
         ReturnFunctions(kMethodKinds, qualifier, lifetime) +
         std::string(close);
}

std::string MethodsCaller(std::string_view head, std::string_view call_scope) {
  return std::string(head) + ReturnVariables(kMethodKinds) +
         "  initial begin\n" + ReturnReads(kMethodKinds, call_scope) +
         "  end\n";
}

TEST(AssocArrayReturnSim, AModuleFunctionReturnsItsAssociativeArray) {
  ExpectEveryKindReturned(kAssocKinds,
                          Within("module m;\n", "", "automatic ", "") +
                              Caller("", "") + "endmodule\n");
}

TEST(AssocArrayReturnSim, AnInterfaceFunctionReturnsItsAssociativeArray) {
  ExpectEveryKindReturned(
      kAssocKinds, Within("interface ifc;\n", "", "automatic ", "") +
                       Caller("", "") +
                       "endinterface\nmodule m;\n  ifc u();\nendmodule\n");
}

TEST(AssocArrayReturnSim, AProgramFunctionReturnsItsAssociativeArray) {
  ExpectEveryKindReturned(kAssocKinds,
                          Within("program prg;\n", "", "automatic ", "") +
                              Caller("", "") +
                              "endprogram\nmodule m;\n  prg r();\nendmodule\n");
}

TEST(AssocArrayReturnSim, APackageFunctionReturnsItsAssociativeArray) {
  ExpectEveryKindReturned(
      kAssocKinds, Within("package p;\n", "", "automatic ", "endpackage\n") +
                       Caller("module m;\n", "p::") + "endmodule\n");
}

TEST(AssocArrayReturnSim, ACompilationUnitFunctionReturnsItsAssociativeArray) {
  ExpectEveryKindReturned(kAssocKinds, Within("", "", "automatic ", "") +
                                           Caller("module m;\n", "") +
                                           "endmodule\n");
}

TEST(AssocArrayReturnSim, AStaticClassMethodReturnsItsAssociativeArray) {
  ExpectEveryKindReturned(kAssocKinds,
                          Within("class C;\n", "static ", "", "endclass\n") +
                              Caller("module m;\n", "C::") + "endmodule\n");
}

TEST(AssocArrayReturnSim, AClassMethodReturnsItsAssociativeArray) {
  ExpectEveryKindReturned(kAssocKinds,
                          Within("class C;\n", "", "", "endclass\n") +
                              Caller("module m;\n  C c = new;\n", "c.") +
                              "endmodule\n");
}

TEST(AssocArrayReturnSim, AGenerateBlockFunctionReturnsItsAssociativeArray) {
  ExpectEveryKindReturned(kAssocKinds,
                          "module m;\n" + ReturnTypedefs(kAssocKinds) +
                              "  if (1) begin : g\n" +
                              ReturnFunctions(kAssocKinds, "", "automatic ") +
                              "  end\n" + Caller("", "g.") + "endmodule\n");
}

TEST(AssocArrayReturnSim, ACheckerFunctionReturnsItsAssociativeArray) {
  ExpectEveryKindReturnedInAChecker(kAssocKinds);
}

TEST(AssocArrayReturnSim, AReturnTypeNamedThroughAnyScopeShapesTheArray) {
  SimFixture f;
  const std::string kSrc =
      "package p;\n"
      "  typedef int pa_t[int];\n"
      "endpackage\n"
      "typedef int ua_t[string];\n"
      "class C;\n"
      "  typedef int ca_t[int];\n"
      "  function ca_t own(); own[0] = 5; own[1] = 6; endfunction\n"
      "  function ua_t unit(); return '{\"a\":5, \"b\":6}; endfunction\n"
      "  static function p::pa_t pkg(); pkg[0] = 5; pkg[1] = 6; endfunction\n"
      "endclass\n"
      "function automatic p::pa_t up(); return '{0:5, 1:6}; endfunction\n"
      "function automatic p::pa_t upn(); upn[0] = 5; upn[1] = 6; endfunction\n"
      "function automatic C::ca_t uc(); return '{0:5, 1:6}; endfunction\n"
      "function automatic C::ca_t ucn(); ucn[0] = 5; ucn[1] = 6; endfunction\n"
      "interface ifc;\n"
      "  function automatic ua_t iu(); iu[\"a\"] = 5; iu[\"b\"] = 6; "
      "endfunction\n"
      "  function automatic p::pa_t ip(); return '{0:5, 1:6}; endfunction\n"
      "endinterface\n"
      "module m;\n"
      "  ifc u();\n"
      "  C c = new;\n"
      "  int ai[int];\n"
      "  int as[string];\n"
      "  initial begin\n"
      "    ai = up(); $display(\"%0d %0d %p\", up().num(), up()[1], ai);\n"
      "    ai = upn(); $display(\"%0d %0d %p\", upn().num(), upn()[1], ai);\n"
      "    ai = uc(); $display(\"%0d %0d %p\", uc().num(), uc()[1], ai);\n"
      "    ai = ucn(); $display(\"%0d %0d %p\", ucn().num(), ucn()[1], ai);\n"
      "    ai = c.own(); $display(\"%0d %0d %p\", c.own().num(), c.own()[1], "
      "ai);\n"
      "    ai = C::pkg(); $display(\"%0d %0d %p\", C::pkg().num(), "
      "C::pkg()[1], ai);\n"
      "    ai = u.ip(); $display(\"%0d %0d %p\", u.ip().num(), u.ip()[1], "
      "ai);\n"
      "    as = c.unit(); $display(\"%0d %0d %p\", c.unit().num(), "
      "c.unit()[\"b\"], as);\n"
      "    as = u.iu(); $display(\"%0d %0d %p\", u.iu().num(), u.iu()[\"b\"], "
      "as);\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunCapture(kSrc, f),
            "2 6 '{0:5, 1:6}\n"
            "2 6 '{0:5, 1:6}\n"
            "2 6 '{0:5, 1:6}\n"
            "2 6 '{0:5, 1:6}\n"
            "2 6 '{0:5, 1:6}\n"
            "2 6 '{0:5, 1:6}\n"
            "2 6 '{0:5, 1:6}\n"
            "2 6 '{\"a\":5, \"b\":6}\n"
            "2 6 '{\"a\":5, \"b\":6}\n")
      << kSrc;
  EXPECT_FALSE(f.has_errors);
}

TEST(AssocArrayReturnSim,
     AResultReturnedThroughAnyNameOrNeverWrittenIsAssignedWhole) {
  SimFixture f;
  const std::string kSrc =
      "package p;\n"
      "  int pv[int];\n"
      "endpackage\n"
      "typedef int ai_t[int];\n"
      "class C;\n"
      "  int cp[int];\n"
      "  function ai_t own_prop(); return cp; endfunction\n"
      "endclass\n"
      "module m;\n"
      "  struct { int a[int]; int y; } hs;\n"
      "  C c = new;\n"
      "  int ai[int];\n"
      "  function automatic ai_t member(); return hs.a; endfunction\n"
      "  function automatic ai_t handle(); return c.cp; endfunction\n"
      "  function automatic ai_t pkg(); return p::pv; endfunction\n"
      "  function automatic ai_t none(); endfunction\n"
      "  initial begin\n"
      "    hs.a[1] = 11; c.cp[2] = 22; p::pv[3] = 33;\n"
      "    ai = member(); $write(\"%p \", ai);\n"
      "    ai = handle(); $write(\"%p \", ai);\n"
      "    ai = c.own_prop(); $write(\"%p \", ai);\n"
      "    ai = pkg(); $write(\"%p \", ai);\n"
      "    ai = none(); $display(\"%0d\", ai.num());\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunCapture(kSrc, f), "'{1:11} '{2:22} '{2:22} '{3:33} 0\n") << kSrc;
  EXPECT_FALSE(f.has_errors);
}

TEST(ReturnedArrayMethodSim, AReturnedAssociativeArrayAnswersEveryMethod) {
  SimFixture f;
  const std::string kSrc =
      "module m;\n"
      "  typedef int ai_t[int];\n"
      "  typedef struct { int a[int]; int y; } sa_t;\n"
      "  function automatic ai_t fa(); return '{2:20, 5:50, 9:90}; "
      "endfunction\n"
      "  function automatic sa_t fs();\n"
      "    fs.a[2] = 20; fs.a[5] = 50; fs.a[9] = 90;\n"
      "  endfunction\n"
      "  int k, r;\n"
      "  initial begin\n"
      "    $write(\"%0d %0d \", fa().exists(5), fa().exists(3));\n"
      "    r = fa().first(k); $write(\"%0d %0d \", r, k);\n"
      "    r = fa().last(k); $write(\"%0d \", k);\n"
      "    k = 2; r = fa().next(k); $write(\"%0d \", k);\n"
      "    k = 9; r = fa().prev(k); $display(\"%0d\", k);\n"
      "    $write(\"%0d %0d \", fs().a.exists(9), fs().a.exists(4));\n"
      "    r = fs().a.first(k); $write(\"%0d %0d \", r, k);\n"
      "    r = fs().a.last(k); $write(\"%0d \", k);\n"
      "    k = 5; r = fs().a.next(k); $write(\"%0d \", k);\n"
      "    k = 5; r = fs().a.prev(k); $display(\"%0d\", k);\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunCapture(kSrc, f), "1 0 1 2 9 5 5\n1 0 1 2 9 9 2\n") << kSrc;
  EXPECT_FALSE(f.has_errors);
}

TEST(ReturnedArrayMethodSim, AReturnedArrayIsReducedAndSearched) {
  SimFixture f;
  const std::string kSrc =
      "module m;\n"
      "  typedef int q_t[$];\n"
      "  typedef int d_t[];\n"
      "  typedef int f_t[3];\n"
      "  typedef struct { int q[$]; int d[]; int f[3]; } s_t;\n"
      "  function automatic q_t fq(); return '{3, 1, 2, 3}; endfunction\n"
      "  function automatic q_t fe(); endfunction\n"
      "  function automatic d_t fd(); return '{4, 6, 4}; endfunction\n"
      "  function automatic f_t ff(); return '{5, 2, 7}; endfunction\n"
      "  function automatic s_t fs();\n"
      "    fs.q = '{3, 1, 2, 3}; fs.d = '{4, 6, 4}; fs.f = '{5, 2, 7};\n"
      "  endfunction\n"
      "  function automatic int inner();\n"
      "    int r[$];\n"
      "    r = fq().find(x) with (x > 1);\n"
      "    return fq().sum() * 10 + r.size();\n"
      "  endfunction\n"
      "  task automatic tk(output int o); o = fd().product(); endtask\n"
      "  int r[$];\n"
      "  int o;\n"
      "  initial begin\n"
      "    tk(o); $display(\"%0d %0d\", inner(), o);\n"
      "    $write(\"%0d %0d %0d %0d %0d \", fq().sum(), fq().product(),\n"
      "           fq().and(), fq().or(), fq().xor());\n"
      "    $display(\"%0d %0d %0d %0d %0d\", fd().sum(), fd().product(),\n"
      "             fd().and(), fd().or(), fd().xor());\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", ff().sum(), fs().f.sum(),\n"
      "             fs().q.sum(), fs().d.product(), fs().q.xor(), "
      "fe().size());\n"
      "    r = fq().min(); $write(\"%0d %0d \", r.size(), r[0]);\n"
      "    r = fq().max(); $write(\"%0d %0d \", r.size(), r[0]);\n"
      "    r = fq().unique(); $write(\"%0d \", r.size());\n"
      "    r = fq().find(x) with (x > 1); $display(\"%0d %0d\", r.size(), "
      "r.sum());\n"
      "    r = fd().find(x) with (x == 4); $write(\"%0d \", r.size());\n"
      "    r = ff().min(); $write(\"%0d \", r[0]);\n"
      "    r = fs().q.find(x) with (x < 3); $write(\"%0d %0d \", r.size(), "
      "r.sum());\n"
      "    r = fs().d.max(); $write(\"%0d %0d \", r.size(), r[0]);\n"
      "    $display(\"%0d\", fs().q.unique().size());\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunCapture(kSrc, f),
            "93 96\n"
            "9 18 0 3 3 14 96 4 6 6\n"
            "14 14 9 96 3 0\n"
            "1 1 1 3 3 3 8\n"
            "2 2 2 3 1 6 3\n")
      << kSrc;
  EXPECT_FALSE(f.has_errors);
}

TEST(ReturnedArrayMethodSim, AnArrayReturnedInEachPlaceAnswersItsMethods) {
  const std::string kPlaces[] = {
      MethodsWithin("module m;\n", "", "automatic ", "") +
          MethodsCaller("", "") + "endmodule\n",
      MethodsWithin("interface ifc;\n", "", "automatic ", "") +
          MethodsCaller("", "") +
          "endinterface\nmodule m;\n  ifc u();\nendmodule\n",
      MethodsWithin("program prg;\n", "", "automatic ", "") +
          MethodsCaller("", "") +
          "endprogram\nmodule m;\n  prg r();\nendmodule\n",
      MethodsWithin("package p;\n", "", "automatic ", "endpackage\n") +
          MethodsCaller("module m;\n", "p::") + "endmodule\n",
      MethodsWithin("", "", "automatic ", "") +
          MethodsCaller("module m;\n", "") + "endmodule\n",
      MethodsWithin("class C;\n", "static ", "", "endclass\n") +
          MethodsCaller("module m;\n", "C::") + "endmodule\n",
      MethodsWithin("class C;\n", "", "", "endclass\n") +
          MethodsCaller("module m;\n  C c = new;\n", "c.") + "endmodule\n",
      "module m;\n" + ReturnTypedefs(kMethodKinds) + "  if (1) begin : g\n" +
          ReturnFunctions(kMethodKinds, "", "automatic ") + "  end\n" +
          MethodsCaller("", "g.") + "endmodule\n",
  };
  for (const std::string& src : kPlaces)
    ExpectEveryKindReturned(kMethodKinds, src);
}

TEST(ReturnedArrayMethodSim,
     AReturnedKeyWalkMembersAndEmptyQueueAnswerInEachPlace) {
  const std::string kPlaces[] = {
      KeyedWithin("module m;\n", "", "automatic ", "") + KeyedCaller("", "") +
          "endmodule\n",
      KeyedWithin("interface ifc;\n", "", "automatic ", "") +
          KeyedCaller("", "") +
          "endinterface\nmodule m;\n  ifc u();\nendmodule\n",
      KeyedWithin("program prg;\n", "", "automatic ", "") +
          KeyedCaller("", "") +
          "endprogram\nmodule m;\n  prg r();\nendmodule\n",
      KeyedWithin("package p;\n", "", "automatic ", "endpackage\n") +
          KeyedCaller("module m;\n", "p::") + "endmodule\n",
      KeyedWithin("", "", "automatic ", "") + KeyedCaller("module m;\n", "") +
          "endmodule\n",
      KeyedWithin("class C;\n", "static ", "", "endclass\n") +
          KeyedCaller("module m;\n", "C::") + "endmodule\n",
      KeyedWithin("class C;\n", "", "", "endclass\n") +
          KeyedCaller("module m;\n  C c = new;\n", "c.") + "endmodule\n",
      "module m;\n" + std::string(kKeyedTypedefs) + "  if (1) begin : g\n" +
          KeyedFunctions("", "automatic ") + "  end\n" + KeyedCaller("", "g.") +
          "endmodule\n",
  };
  for (const std::string& src : kPlaces) {
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f), KeyedExpected()) << src;
    EXPECT_FALSE(f.has_errors) << src;
  }
}

TEST(ReturnedArrayMethodSim,
     ACheckersReturnedKeyWalkMembersAndEmptyQueueAnswerInItsFinalProcedure) {
  SimFixture f;
  const std::string kSrc =
      KeyedWithin("checker chk(input logic clk);\n", "", "automatic ", "") +
      "  final begin\n" + KeyedReads("") + "  end\n" +
      "endchecker\n"
      "module m;\n  logic clk;\n  chk c(clk);\nendmodule\n";
  EXPECT_EQ(RunCaptureThroughFinals(ElaborateSrc, kSrc, f), KeyedExpected())
      << kSrc;
  EXPECT_FALSE(f.has_errors);
}

TEST(ReturnedArrayMethodSim, ACheckerFunctionsReturnedArrayAnswersItsMethods) {
  ExpectEveryKindReturnedInAChecker(kMethodKinds);
}

TEST(ReturnedArrayMethodSim,
     AReturnTypeWrittenThroughAPackageATypeParameterOrATypeReferenceAnswers) {
  SimFixture f;
  const std::string kSrc =
      "package tp;\n"
      "  typedef int q_t[$];\n"
      "endpackage\n"
      "module m;\n"
      "  typedef int q_t[$];\n"
      "  typedef int a_t[int];\n"
      "  parameter type QT = q_t;\n"
      "  localparam type AT = a_t;\n"
      "  q_t like;\n"
      "  function automatic QT fp(); return '{2, 9, 4}; endfunction\n"
      "  function automatic AT fa(); return '{1:10, 3:30}; endfunction\n"
      "  function automatic type(like) ft(); return '{6, 1}; endfunction\n"
      "  function automatic tp::q_t fk(); return '{8, 3}; endfunction\n"
      "  int r[$];\n"
      "  initial begin\n"
      "    $write(\"%0d %0d %0d %0d %0d \", fp().sum(), fa().exists(3),\n"
      "           fa().exists(2), ft().sum(), fk().sum());\n"
      "    r = fp().max(); $write(\"%0d \", r[0]);\n"
      "    r = ft().find(x) with (x < 5); $display(\"%0d\", r[0]);\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunCapture(kSrc, f), "15 1 0 7 11 9 1\n") << kSrc;
  EXPECT_FALSE(f.has_errors);
}

TEST(ReturnedArrayMethodSim,
     AClassMethodReturningATypeReferenceAnswersItsMethods) {
  SimFixture f;
  const std::string kSrc =
      "module m;\n"
      "  typedef int q_t[$];\n"
      "  q_t like;\n"
      "  class C;\n"
      "    static int sl[$];\n"
      "    function type(like) cm(); return '{6, 1, 4}; endfunction\n"
      "    static function type(sl) sm(); return '{2, 9, 5}; endfunction\n"
      "    function int inner();\n"
      "      return cm().sum() + sm().max().sum();\n"
      "    endfunction\n"
      "  endclass\n"
      "  C c = new;\n"
      "  int r[$];\n"
      "  initial begin\n"
      "    $write(\"%0d %0d %0d \", c.cm().sum(), C::sm().sum(), c.inner());\n"
      "    r = c.cm().find(x) with (x > 3);\n"
      "    $write(\"%0d %0d \", r.size(), r.sum());\n"
      "    r = C::sm().min(); $display(\"%0d\", r[0]);\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunCapture(kSrc, f), "11 16 20 2 10 2\n") << kSrc;
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
