#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr const char* kOutside =
    "package p;\n"
    "  parameter int S = 1;\n"
    "  parameter string T = \"ab\";\n"
    "endpackage\n"
    "package q;\n"
    "  parameter string S = \"cd\";\n"
    "  parameter int T = 2;\n"
    "endpackage\n"
    "module sub #(parameter string P = \"\") ();\n"
    "endmodule\n"
    "class C #(string P = \"\");\n"
    "endclass\n";

constexpr const char* kModule =
    "module m;\n"
    "  localparam string S = \"xy\";\n"
    "  localparam int T = 2;\n";

struct Place {
  const char* before;
  const char* after;
};

void ExpectReported(const std::string& src, std::string_view value,
                    bool reported) {
  SCOPED_TRACE(src);
  ElabFixture f;
  ElaborateSrc(src, f, "m");
  EXPECT_EQ(f.diag.HasErrors(), reported) << ErrorsOf(f.diag.Diagnostics());
  if (!reported) return;
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "is not assignment compatible with its type",
                            LineHolding(src, value), "6.20.2"));
}

std::string Written(const Place& place, std::string_view name) {
  return std::string(place.before).append(name).append(place.after);
}

void ExpectTakesIntS(const std::string& ahead, const Place& place,
                     const std::string& behind) {
  ExpectReported(ahead + Written(place, "S") + behind, Written(place, "S"),
                 true);
  ExpectReported(ahead + Written(place, "T") + behind, Written(place, "T"),
                 false);
}

void ExpectTakesStringS(const std::string& ahead, const Place& place,
                        const std::string& behind) {
  ExpectReported(ahead + Written(place, "S") + behind, Written(place, "S"),
                 false);
  ExpectReported(ahead + Written(place, "T") + behind, Written(place, "T"),
                 true);
}

constexpr Place kConstant = {"localparam string R = ", ";\n"};

constexpr Place kBlocks[] = {
    {"if (1) begin : g\n", "end\n"},
    {"case (1)\n1: begin : g\n", "end\nendcase\n"},
    {"for (genvar k = 0; k < 1; k++) begin : g\n", "end\n"},
};

constexpr const char* kImportsOfP[] = {
    "import p::S, p::T;\n",
    "import p::*;\n",
    "import q::*;\nimport p::S, p::T;\n",
    "import p::S, p::T;\nimport q::*;\n",
};

TEST(ConstantValueType, AGenerateBlocksImportGivesIt) {
  const std::string kAhead = std::string(kOutside) + kModule;
  for (const Place& block : kBlocks) {
    for (const char* imports : kImportsOfP) {
      ExpectTakesIntS(kAhead + block.before + imports, kConstant,
                      std::string(block.after) + "endmodule\n");
      ExpectTakesIntS(kAhead + block.before + imports + "if (1) begin : h\n",
                      kConstant,
                      std::string("end\n") + block.after + "endmodule\n");
    }
  }
}

TEST(ConstantValueType, AnInnerBlocksImportComesBeforeAnOuterOnes) {
  const std::string kAhead = std::string(kOutside) + kModule;
  for (const char* imports : kImportsOfP) {
    ExpectTakesIntS(kAhead +
                        "if (1) begin : g\nimport q::S, q::T;\n"
                        "if (1) begin : h\n" +
                        imports,
                    kConstant, "end\nend\nendmodule\n");
  }
}

TEST(ConstantValueType, AnImportGivesItOnlyBelowItAndInItsBlock) {
  const std::string kAhead = std::string(kOutside) + kModule;
  ExpectTakesStringS(kAhead + "if (1) begin : g\n", kConstant,
                     "import p::*;\nend\nendmodule\n");
  ExpectTakesStringS(
      kAhead + "if (1) begin : g\nimport p::*;\nend\nif (1) begin : h\n",
      kConstant, "end\nendmodule\n");
  ExpectTakesStringS(kAhead + "if (1) begin : g\nimport p::*;\nend\n",
                     kConstant, "endmodule\n");
}

TEST(ConstantValueType, ABlockWhoseNameBeginsTheSameDoesNotGiveIt) {
  const std::string kAhead = std::string(kOutside) + kModule;
  for (const char* declared :
       {"import p::*;\n",
        "localparam int S = 1;\nlocalparam string T = \"a\";\n",
        "enum {S} e;\nlocalparam string T = \"a\";\n"}) {
    ExpectTakesStringS(
        kAhead + "if (1) begin : g\n" + declared + "end\nif (1) begin : g_h\n",
        kConstant, "end\nendmodule\n");
  }
}

TEST(ConstantValueType, AnUntypedConstantOfTheBlockTakesTheImportedType) {
  ExpectTakesIntS(
      std::string(kOutside) + kModule + "if (1) begin : g\nimport p::*;\n",
      {"localparam U = ", "; localparam string R = U;\n"}, "end\nendmodule\n");
}

TEST(ConstantValueType, AValueWrittenForAnInstanceOrAClassTakesTheImport) {
  constexpr Place kWritten[] = {
      {"sub #(.P(", ")) u ();\n"},
      {"sub #(", ") u ();\n"},
      {"sub u (); defparam u.P = ", ";\n"},
      {"C #(", ") h;\n"},
      {"initial begin C #(", ") h; end\n"},
      {"initial begin localparam string R = ", "; end\n"},
      {"function void f(); localparam string R = ", "; endfunction\n"},
  };
  for (const Place& written : kWritten) {
    ExpectTakesIntS(
        std::string(kOutside) + kModule + "if (1) begin : g\nimport p::*;\n",
        written, "end\nendmodule\n");
    ExpectTakesStringS(std::string(kOutside) + kModule + "if (1) begin : g\n",
                       written, "end\nendmodule\n");
  }
}

TEST(ConstantValueType, AnExplicitImportComesBeforeAWildcardInEveryScope) {
  for (const char* imports : kImportsOfP) {
    ExpectTakesIntS(std::string(kOutside) + "module m;\n" + imports, kConstant,
                    "endmodule\n");
    ExpectTakesIntS(std::string(kOutside) + imports + "module m;\n", kConstant,
                    "endmodule\n");
    ExpectTakesIntS(std::string(kOutside) + "package r;\n" + imports, kConstant,
                    "endpackage\nmodule m;\nendmodule\n");
    ExpectTakesIntS(
        std::string(kOutside) + kModule + "initial begin\n" + imports,
        kConstant, "end\nendmodule\n");
  }
}

TEST(ConstantValueType, ANestedProceduralBlocksImportHidesAnOuterConstant) {
  const std::string kAhead = std::string(kOutside) +
                             "module m;\n"
                             "initial begin\n"
                             "localparam string S = \"xy\";\n"
                             "localparam int T = 2;\n"
                             "begin\n";
  ExpectTakesIntS(kAhead + "import p::*;\n", kConstant,
                  "end\nend\nendmodule\n");
  ExpectTakesStringS(kAhead, kConstant, "end\nend\nendmodule\n");
  ExpectTakesStringS(kAhead + "import p::*;\nend\nbegin\n", kConstant,
                     "end\nend\nendmodule\n");
}

TEST(ConstantValueType, ALoopIndexHidesAnOuterConstantOfItsName) {
  const std::string kAhead =
      "parameter string i = \"xy\";\n"
      "module m;\n"
      "genvar i;\n"
      "for (i = 0; i < 1; i++) begin : g\n";
  ExpectReported(kAhead + "localparam int R = i;\nend\nendmodule\n", "R = i;",
                 false);
  ExpectReported(kAhead + "localparam string R = i;\nend\nendmodule\n",
                 "R = i;", true);
  ExpectReported(
      "parameter string i = \"xy\";\nmodule m;\n"
      "localparam string R = i;\nendmodule\n",
      "R = i;", false);
}

}  // namespace
