#include <gtest/gtest.h>

#include <cstddef>
#include <iterator>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

struct AssocKind {
  std::string_view tag;
  std::string_view index;
  std::string_view pattern;
  std::string_view fill;
  std::string_view key;
  std::string_view printed;
};

constexpr AssocKind kKinds[] = {
    {"ai", "int", "'{0:5, 1:6}", "{N}[0] = 5; {N}[1] = 6;", "1",
     "2 2 6 '{0:5, 1:6}"},
    {"as", "string", "'{\"a\":5, \"b\":6}", "{N}[\"a\"] = 5; {N}[\"b\"] = 6;",
     "\"b\"", "2 2 6 '{\"a\":5, \"b\":6}"},
};

constexpr std::string_view kWays[] = {"p", "n", "l"};

std::string Replaced(std::string text, std::string_view marker,
                     std::string_view with) {
  for (std::size_t at = text.find(marker); at != std::string::npos;
       at = text.find(marker, at + with.size())) {
    text.replace(at, marker.size(), with);
  }
  return text;
}

std::string Body(const AssocKind& kind, std::string_view way,
                 std::string_view name) {
  if (way == "p")
    return std::string("return ") + std::string(kind.pattern) + ";";
  if (way == "n") return Replaced(std::string(kind.fill), "{N}", name);
  return "t_" + std::string(kind.tag) + " l; " +
         Replaced(std::string(kind.fill), "{N}", "l") + " return l;";
}

std::string Typedefs() {
  std::string text;
  for (const AssocKind& kind : kKinds) {
    text += "  typedef int t_" + std::string(kind.tag) + "[" +
            std::string(kind.index) + "];\n";
  }
  return text;
}

std::string Functions(std::string_view qualifier, std::string_view lifetime) {
  std::string text;
  for (const AssocKind& kind : kKinds) {
    for (std::string_view way : kWays) {
      const std::string kName = std::string(kind.tag) + std::string(way);
      text += "  " + std::string(qualifier) + "function " +
              std::string(lifetime) + "t_" + std::string(kind.tag) + " " +
              kName + "(); " + Body(kind, way, kName) + " endfunction\n";
    }
  }
  return text;
}

std::string Variables() {
  std::string text;
  for (const AssocKind& kind : kKinds) {
    text += "  int v_" + std::string(kind.tag) + "[" + std::string(kind.index) +
            "];\n";
  }
  return text;
}

std::string Reads(std::string_view call_scope) {
  std::string text;
  for (const AssocKind& kind : kKinds) {
    for (std::string_view way : kWays) {
      const std::string kCall = std::string(call_scope) +
                                std::string(kind.tag) + std::string(way) + "()";
      const std::string kVar = "v_" + std::string(kind.tag);
      text += "    $write(\"%0d %0d %0d \", " + kCall + ".size(), " + kCall +
              ".num(), " + kCall + "[" + std::string(kind.key) + "]); " + kVar +
              " = " + kCall + "; $display(\"%p\", " + kVar + ");\n";
    }
  }
  return text;
}

std::string Expected() {
  std::string text;
  for (const AssocKind& kind : kKinds) {
    for (std::size_t i = 0; i < std::size(kWays); ++i) {
      text += std::string(kind.printed) + "\n";
    }
  }
  return text;
}

void ExpectEveryAssocReturned(const std::string& src) {
  SimFixture f;
  EXPECT_EQ(RunCapture(src, f), Expected()) << src;
  EXPECT_FALSE(f.has_errors);
}

TEST(AssocArrayReturnSim, AModuleFunctionReturnsItsAssociativeArray) {
  ExpectEveryAssocReturned(
      "module m;\n" + Typedefs() + Functions("", "automatic ") + Variables() +
      "  initial begin\n" + Reads("") + "  end\nendmodule\n");
}

TEST(AssocArrayReturnSim, AnInterfaceFunctionReturnsItsAssociativeArray) {
  ExpectEveryAssocReturned("interface ifc;\n" + Typedefs() +
                           Functions("", "automatic ") + Variables() +
                           "  initial begin\n" + Reads("") +
                           "  end\nendinterface\n"
                           "module m;\n  ifc u();\nendmodule\n");
}

TEST(AssocArrayReturnSim, AProgramFunctionReturnsItsAssociativeArray) {
  ExpectEveryAssocReturned("program prg;\n" + Typedefs() +
                           Functions("", "automatic ") + Variables() +
                           "  initial begin\n" + Reads("") +
                           "  end\nendprogram\n"
                           "module m;\n  prg r();\nendmodule\n");
}

TEST(AssocArrayReturnSim, APackageFunctionReturnsItsAssociativeArray) {
  ExpectEveryAssocReturned(
      "package p;\n" + Typedefs() + Functions("", "automatic ") +
      "endpackage\n"
      "module m;\n" +
      Variables() + "  initial begin\n" + Reads("p::") + "  end\nendmodule\n");
}

TEST(AssocArrayReturnSim, ACompilationUnitFunctionReturnsItsAssociativeArray) {
  ExpectEveryAssocReturned(Typedefs() + Functions("", "automatic ") +
                           "module m;\n" + Variables() + "  initial begin\n" +
                           Reads("") + "  end\nendmodule\n");
}

TEST(AssocArrayReturnSim, AStaticClassMethodReturnsItsAssociativeArray) {
  ExpectEveryAssocReturned(
      "class C;\n" + Typedefs() + Functions("static ", "") +
      "endclass\n"
      "module m;\n" +
      Variables() + "  initial begin\n" + Reads("C::") + "  end\nendmodule\n");
}

TEST(AssocArrayReturnSim, AClassMethodReturnsItsAssociativeArray) {
  ExpectEveryAssocReturned("class C;\n" + Typedefs() + Functions("", "") +
                           "endclass\n"
                           "module m;\n  C c = new;\n" +
                           Variables() + "  initial begin\n" + Reads("c.") +
                           "  end\nendmodule\n");
}

}  // namespace
