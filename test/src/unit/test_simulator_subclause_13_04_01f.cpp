#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

constexpr std::string_view kTypes =
    "  typedef enum {RED, GREEN, BLUE} color_t;\n"
    "  typedef struct {int q[$]; int d[]; int f[2]; int a[string];\n"
    "                  string s; color_t c; bit [7:0] b;} st_t;\n";

std::string Fill(std::string_view name, std::string_view scope) {
  const std::string kN(name);
  return kN + ".q = '{1, 2}; " + kN + ".d = new[3]; " + kN + ".d[2] = 7; " +
         kN + ".f = '{8, 9}; " + kN + ".a[\"x\"] = 5; " + kN +
         ".a[\"y\"] = 6; " + kN + ".s = \"abc\"; " + kN +
         ".c = " + std::string(scope) + "BLUE; " + kN + ".b = 8'h04;";
}

std::string TypedFunctions(std::string_view head, std::string_view type,
                           std::string_view scope) {
  const std::string kHead = "  " + std::string(head);
  const std::string kType(type);
  return kHead + kType + " fl(); " + kType + " l; " + Fill("l", scope) +
         " return l; endfunction\n" + kHead + kType + " fn(); " +
         Fill("fn", scope) + " endfunction\n";
}

std::string Functions(std::string_view qualifier, std::string_view lifetime) {
  return TypedFunctions(
      std::string(qualifier) + "function " + std::string(lifetime), "st_t", "");
}

constexpr std::string_view kVariables =
    "  int vq[$]; int vd[]; int vf[2]; int va[string];\n";

constexpr std::string_view kNames[] = {"fl", "fn"};

std::string CountReads(const std::string& call) {
  return "    $display(\"%0d %0d %0d %0d\", " + call + ".q.size(), " + call +
         ".d.size(), " + call + ".f.size(), " + call + ".a.num());\n" +
         "    $display(\"%0d %0d %0d %0d\", " + call + ".q[1], " + call +
         ".d[2], " + call + ".f[1], " + call + ".a[\"y\"]);\n";
}

std::string TextReads(const std::string& call) {
  return "    $display(\"%0d %s %0d %0d\", " + call + ".s.len(), " + call +
         ".c.name(), " + call + ".b[2], " + call + ".b[1]);\n";
}

std::string ReadsOf(const std::string& call) {
  return CountReads(call) + "    vq = " + call + ".q; vd = " + call +
         ".d; vf = " + call + ".f; va = " + call + ".a;\n" +
         "    $display(\"%p %p %p %p\", vq, vd, vf, va);\n" + TextReads(call);
}

std::string Reads(std::string_view scope) {
  std::string text;
  for (std::string_view name : kNames) {
    text += ReadsOf(std::string(scope) + std::string(name) + "()");
  }
  return text;
}

constexpr std::string_view kEachWay =
    "2 3 2 2\n2 7 9 6\n'{1, 2} '{0, 0, 7} '{8, 9} '{\"x\":5, \"y\":6}\n"
    "3 BLUE 1 0\n";

void ExpectMembersRead(const std::string& src, const std::string& expected) {
  SimFixture f;
  EXPECT_EQ(RunCapture(src, f), expected) << src;
  EXPECT_FALSE(f.has_errors) << src;
}

void ExpectEveryMemberReturned(const std::string& src) {
  ExpectMembersRead(src, std::string(kEachWay) + std::string(kEachWay));
}

TEST(ReturnedStructArrayMemberSim, FromAModuleFunction) {
  ExpectEveryMemberReturned("module m;\n" + std::string(kTypes) +
                            Functions("", "automatic ") +
                            std::string(kVariables) + "  initial begin\n" +
                            Reads("") + "  end\nendmodule\n");
}

TEST(ReturnedStructArrayMemberSim, FromAPackageFunction) {
  ExpectEveryMemberReturned("package p;\n" + std::string(kTypes) +
                            Functions("", "automatic ") +
                            "endpackage\n"
                            "module m;\n" +
                            std::string(kVariables) + "  initial begin\n" +
                            Reads("p::") + "  end\nendmodule\n");
}

TEST(ReturnedStructArrayMemberSim, FromACompilationUnitFunction) {
  ExpectEveryMemberReturned(std::string(kTypes) + Functions("", "automatic ") +
                            "module m;\n" + std::string(kVariables) +
                            "  initial begin\n" + Reads("") +
                            "  end\nendmodule\n");
}

TEST(ReturnedStructArrayMemberSim, FromAStaticClassMethod) {
  ExpectEveryMemberReturned("class C;\n" + std::string(kTypes) +
                            Functions("static ", "") +
                            "endclass\n"
                            "module m;\n" +
                            std::string(kVariables) + "  initial begin\n" +
                            Reads("C::") + "  end\nendmodule\n");
}

TEST(ReturnedStructArrayMemberSim, FromAClassMethod) {
  ExpectEveryMemberReturned("class C;\n" + std::string(kTypes) +
                            Functions("", "") +
                            "endclass\n"
                            "module m;\n  C c = new;\n" +
                            std::string(kVariables) + "  initial begin\n" +
                            Reads("c.") + "  end\nendmodule\n");
}

TEST(ReturnedStructArrayMemberSim, FromAnInterfaceFunction) {
  ExpectEveryMemberReturned(
      "interface ifc;\n" + std::string(kTypes) + Functions("", "automatic ") +
      std::string(kVariables) + "  initial begin\n" + Reads("") +
      "  end\nendinterface\n"
      "module m;\n  ifc u();\nendmodule\n");
}

TEST(ReturnedStructArrayMemberSim, FromAProgramFunction) {
  ExpectEveryMemberReturned(
      "program prg;\n" + std::string(kTypes) + Functions("", "automatic ") +
      std::string(kVariables) + "  initial begin\n" + Reads("") +
      "  end\nendprogram\n"
      "module m;\n  prg r();\nendmodule\n");
}

TEST(ReturnedStructArrayMemberSim, FromAGenerateBlockFunction) {
  ExpectEveryMemberReturned(
      "module m;\n" + std::string(kTypes) + "  if (1) begin : g\n" +
      Functions("", "automatic ") + "  end\n" + std::string(kVariables) +
      "  initial begin\n" + Reads("g.") + "  end\nendmodule\n");
}

TEST(ReturnedStructArrayMemberSim, FromACheckerFunction) {
  std::string reads;
  for (std::string_view name : kNames) {
    const std::string kCall = std::string(name) + "()";
    reads += CountReads(kCall) + TextReads(kCall);
  }
  const std::string kSrc = "checker chk(input logic clk);\n" +
                           std::string(kTypes) + Functions("", "automatic ") +
                           "  final begin\n" + reads +
                           "  end\n"
                           "endchecker\n"
                           "module m;\n  logic clk;\n  chk c(clk);\n"
                           "endmodule\n";
  SimFixture f;
  EXPECT_EQ(RunCaptureThroughFinals(ElaborateSrc, kSrc, f),
            "2 3 2 2\n2 7 9 6\n3 BLUE 1 0\n2 3 2 2\n2 7 9 6\n3 BLUE 1 0\n")
      << kSrc;
  EXPECT_FALSE(f.has_errors);
}

TEST(ReturnedStructArrayMemberSim, ATypeNamedThroughAnotherScope) {
  ExpectEveryMemberReturned(
      "package p;\n" + std::string(kTypes) +
      "endpackage\n"
      "module m;\n" +
      TypedFunctions("function automatic ", "p::st_t", "p::") +
      std::string(kVariables) + "  initial begin\n" + Reads("") +
      "  end\nendmodule\n");
  ExpectEveryMemberReturned(
      "class C;\n" + std::string(kTypes) + "endclass\n" +
      TypedFunctions("function automatic ", "C::st_t", "C::") + "module m;\n" +
      std::string(kVariables) + "  initial begin\n" + Reads("") +
      "  end\nendmodule\n");
  ExpectEveryMemberReturned(std::string(kTypes) + "class D;\n" +
                            TypedFunctions("function ", "st_t", "") +
                            "endclass\n"
                            "module m;\n  D d = new;\n" +
                            std::string(kVariables) + "  initial begin\n" +
                            Reads("d.") + "  end\nendmodule\n");
}

TEST(ReturnedStructArrayMemberSim, AStructureTypeWrittenInPlace) {
  ExpectMembersRead(
      "module m;\n"
      "  typedef enum {RED, GREEN, BLUE} color_t;\n"
      "  function automatic struct {int q[$]; int d[]; int f[2];\n"
      "      int a[string]; string s; color_t c; bit [7:0] b;} fn();\n    " +
          Fill("fn", "") + "\n  endfunction\n" + std::string(kVariables) +
          "  initial begin\n" + ReadsOf("fn()") + "  end\nendmodule\n",
      std::string(kEachWay));
}

}  // namespace
