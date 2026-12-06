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

std::string Reads(std::string_view scope) {
  std::string text;
  for (std::string_view name : kNames) {
    const std::string kF = std::string(scope) + std::string(name) + "()";
    text += "    $display(\"%0d %0d %0d %0d\", " + kF + ".q.size(), " + kF +
            ".d.size(), " + kF + ".f.size(), " + kF + ".a.num());\n";
    text += "    $display(\"%0d %0d %0d %0d\", " + kF + ".q[1], " + kF +
            ".d[2], " + kF + ".f[1], " + kF + ".a[\"y\"]);\n";
    text += "    vq = " + kF + ".q; vd = " + kF + ".d; vf = " + kF +
            ".f; va = " + kF + ".a;\n";
    text += "    $display(\"%p %p %p %p\", vq, vd, vf, va);\n";
    text += "    $display(\"%0d %s %0d %0d\", " + kF + ".s.len(), " + kF +
            ".c.name(), " + kF + ".b[2], " + kF + ".b[1]);\n";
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
