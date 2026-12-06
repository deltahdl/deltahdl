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

std::string Fill(std::string_view name) {
  const std::string kN(name);
  return kN + ".q = '{1, 2}; " + kN + ".d = new[3]; " + kN + ".d[2] = 7; " +
         kN + ".f = '{8, 9}; " + kN + ".a[\"x\"] = 5; " + kN +
         ".a[\"y\"] = 6; " + kN + ".s = \"abc\"; " + kN + ".c = BLUE; " + kN +
         ".b = 8'h04;";
}

std::string Functions(std::string_view qualifier, std::string_view lifetime) {
  const std::string kHead =
      "  " + std::string(qualifier) + "function " + std::string(lifetime);
  return kHead + "st_t fl(); st_t l; " + Fill("l") +
         " return l; endfunction\n" + kHead + "st_t fn(); " + Fill("fn") +
         " endfunction\n";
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

void ExpectEveryMemberReturned(const std::string& src) {
  SimFixture f;
  EXPECT_EQ(RunCapture(src, f), std::string(kEachWay) + std::string(kEachWay))
      << src;
  EXPECT_FALSE(f.has_errors) << src;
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

}  // namespace
