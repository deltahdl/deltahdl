#include <gtest/gtest.h>

#include <string>
#include <utility>

#include "fixture_simulator.h"

using namespace delta;

namespace {

void ExpectOutput(const std::string& src, const std::string& expected) {
  SCOPED_TRACE(src);
  SimFixture f;
  EXPECT_EQ(RunCaptureThroughFinals(ElaborateSrc, src, f), expected);
  EXPECT_FALSE(f.diag.HasErrors());
}

constexpr const char* kConstants =
    "package pk; parameter int V = 1; parameter int G = 100; "
    "parameter real R = 1.5; function int F(); return 1; endfunction "
    "typedef logic [1:0] T; endpackage\n";

TEST(LocalNameHidingAWildcardName, ALocalparamInAConstantAndAProcess) {
  ExpectOutput(std::string(kConstants) +
                   "module top; import pk::*; localparam int V = 7; "
                   "localparam int L = V; int r; initial begin r = V; "
                   "$display(\"%0d %0d\", L, r); end endmodule\n",
               "7 7\n");
}

TEST(LocalNameHidingAWildcardName, AVariableOrNetInAProcess) {
  for (const char* decl : {"int V = 7;", "wire [7:0] V = 7;"}) {
    ExpectOutput(std::string(kConstants) + "module top; import pk::*; " + decl +
                     " initial #1 $display(\"%0d\", V); endmodule\n",
                 "7\n");
  }
}

TEST(LocalNameHidingAWildcardName, DISABLED_AFunctionCalledInAConstant) {
  ExpectOutput(std::string(kConstants) +
                   "module top; import pk::*; function int F(); return 7; "
                   "endfunction localparam int L = F(); "
                   "initial $display(\"%0d %0d\", L, F()); endmodule\n",
               "7 7\n");
}

TEST(LocalNameHidingAWildcardName, ATypedefInAConstantAndADeclaration) {
  ExpectOutput(std::string(kConstants) +
                   "module top; import pk::*; typedef logic [5:0] T; "
                   "localparam int L = $bits(T); T v; "
                   "initial $display(\"%0d %0d\", L, $bits(v)); endmodule\n",
               "6 6\n");
}

TEST(LocalNameHidingAWildcardName, AGenvarHidingAnIntegerParameter) {
  ExpectOutput(std::string(kConstants) +
                   "module top; import pk::*; "
                   "for (genvar G = 0; G < 2; G++) begin : b "
                   "localparam int L = G; initial $display(\"%0d %0d\", G, L); "
                   "end endmodule\n",
               "0 0\n1 1\n");
}

TEST(LocalNameHidingAWildcardName, DISABLED_AGenvarHidingARealParameter) {
  ExpectOutput(std::string(kConstants) +
                   "module top; import pk::*; "
                   "for (genvar R = 0; R < 2; R++) begin : b "
                   "localparam int L = R; initial $display(\"%0d %0d\", R, L); "
                   "end endmodule\n",
               "0 0\n1 1\n");
}

TEST(LocalNameHidingAWildcardName, ALocalparamInEachOtherScope) {
  ExpectOutput(std::string(kConstants) +
                   "interface ifc; import pk::*; localparam int V = 7; "
                   "localparam int L = V; initial $display(\"%0d %0d\", L, V); "
                   "endinterface\n"
                   "module top; ifc i(); endmodule\n",
               "7 7\n");
  ExpectOutput(std::string(kConstants) +
                   "program pg; import pk::*; localparam int V = 7; "
                   "localparam int L = V; initial $display(\"%0d %0d\", L, V); "
                   "endprogram\n"
                   "module top; pg u(); endmodule\n",
               "7 7\n");
  ExpectOutput(std::string(kConstants) +
                   "package q; import pk::*; localparam int V = 7; "
                   "localparam int L = V; endpackage\n"
                   "module top; initial $display(\"%0d\", q::L); endmodule\n",
               "7\n");
  ExpectOutput(std::string(kConstants) +
                   "module top; import pk::*; if (1) begin : g "
                   "localparam int V = 7; localparam int L = V; "
                   "initial $display(\"%0d %0d\", L, V); end endmodule\n",
               "7 7\n");
}

TEST(LocalNameHidingAWildcardName, DISABLED_AUnitLocalparamReadFromAModule) {
  ExpectOutput(std::string(kConstants) +
                   "import pk::*; localparam int V = 7; localparam int L = V;\n"
                   "module top; initial $display(\"%0d %0d\", L, V); "
                   "endmodule\n",
               "7 7\n");
}

constexpr const char* kTypeReads =
    "localparam int L = $bits(T); T v; "
    "initial $display(\"%0d %0d\", L, $bits(v)); ";

constexpr const char* kOverridden =
    "module top; e #(logic [5:0]) u(); endmodule\n";

constexpr const char* kDefaulted = "module top; e u(); endmodule\n";

std::string ElementSource(const std::string& head, const char* name,
                          const std::string& tail, const char* top) {
  return head + name + tail + top;
}

TEST(LocalNameHidingAWildcardName, ATypeParameterOfTheImportingElement) {
  struct ImportPlace {
    const char* unit;
    const char* header;
    const char* body;
  };
  for (const auto& [kUnit, kHeader, kBody] :
       {ImportPlace{"", " import pk::*;", ""},
        {"import pk::*;\n", "", ""},
        {"", "", "import pk::*; "}}) {
    for (const auto& [kKeyword, kEnd] :
         {std::pair<const char*, const char*>{"module", "endmodule"},
          {"interface", "endinterface"},
          {"program", "endprogram"}}) {
      const std::string kHead = std::string(kConstants) + kUnit + kKeyword +
                                " e" + kHeader + " #(parameter type ";
      const std::string kTail =
          std::string(" = logic [3:0]); ") + kBody + kTypeReads + kEnd + "\n";
      ExpectOutput(ElementSource(kHead, "T", kTail, kOverridden), "6 6\n");
      ExpectOutput(ElementSource(kHead, "T", kTail, kDefaulted), "4 4\n");
      ExpectOutput(ElementSource(kHead, "U", kTail, kDefaulted), "2 2\n");
    }
  }
}

TEST(LocalNameHidingAWildcardName, ATypeDeclaredBeforeTheImport) {
  for (const char* decl :
       {"typedef logic [5:0] T; ", "localparam type T = logic [5:0]; "}) {
    ExpectOutput(std::string(kConstants) + "module top; " + decl +
                     "import pk::*; " + kTypeReads + "endmodule\n",
                 "6 6\n");
    ExpectOutput(std::string(kConstants) + "module top; if (1) begin : g " +
                     decl + "import pk::*; " + kTypeReads + "end endmodule\n",
                 "6 6\n");
    ExpectOutput(std::string(kConstants) + "module top; " + decl +
                     "if (1) begin : g import pk::*; " + kTypeReads +
                     "end endmodule\n",
                 "2 2\n");
  }
  const std::string kOverridable =
      std::string(kConstants) +
      "module e; parameter type T = logic [3:0]; import pk::*; " + kTypeReads +
      "endmodule\n";
  ExpectOutput(
      kOverridable + "module top; e #(.T(logic [5:0])) u(); endmodule\n",
      "6 6\n");
  ExpectOutput(kOverridable + kDefaulted, "4 4\n");
}

constexpr const char* kShadowPackages =
    "package p; int c = 1; typedef enum {A, FALSE} bool_t; endpackage\n"
    "package p2; int c = 2; endpackage\n"
    "package p3; int c = 3; endpackage\n";

TEST(LocalNameHidingAWildcardName, AVariableInEachScopeHidesIt) {
  for (const char* src :
       {"module top; function automatic int f(); import p::*; int c = 5; "
        "return c; endfunction initial $display(\"%0d\", f()); endmodule\n",
        "module top; task automatic t(output int o); import p::*; int c = 5; "
        "o = c; endtask int r; initial begin t(r); $display(\"%0d\", r); end "
        "endmodule\n",
        "module top; import p::*; function automatic int f(); int c = 5; "
        "return c; endfunction initial $display(\"%0d\", f()); endmodule\n",
        "interface ifc; import p::*; int c = 5; "
        "initial $display(\"%0d\", c); endinterface\n"
        "module top; ifc i(); endmodule\n",
        "program pg; import p::*; int c = 5; "
        "initial $display(\"%0d\", c); endprogram\n"
        "module top; pg u(); endmodule\n"}) {
    ExpectOutput(std::string(kShadowPackages) + src, "5\n");
  }
}

TEST(LocalNameHidingAWildcardName, OtherNamesStillComeFromThePackage) {
  ExpectOutput(std::string(kShadowPackages) +
                   "module top; import p::*; int c = 5; "
                   "initial $display(\"%0d %0d\", c, FALSE); endmodule\n",
               "5 1\n");
}

TEST(ExplicitImportBinding, AnExplicitImportBeatsTwoWildcardImports) {
  ExpectOutput(std::string(kShadowPackages) +
                   "module top; import p::*; import p2::*; import p3::c; "
                   "initial $display(\"%0d\", c); endmodule\n",
               "3\n");
}

TEST(ExplicitImportBinding, InAGenerateBlockItBeatsAWildcardInEitherOrder) {
  for (const char* imports :
       {"import p::*; import p3::c;", "import p3::c; import p::*;"}) {
    ExpectOutput(std::string(kShadowPackages) +
                     "module top; int c = 5; if (1) begin : g " + imports +
                     " initial $display(\"%0d\", c); end "
                     "if (1) begin : h initial #1 $display(\"%0d\", c); end "
                     "endmodule\n",
                 "3\n5\n");
  }
}

TEST(SubroutineCallBinding, TheSectionsExample3BindsToTheOuterFunction) {
  ExpectOutput(
      "package p; function int f(); return 1; endfunction endpackage\n"
      "module top; int x; if (1) begin : b initial x = f(); import p::*; "
      "end function int f(); return 2; endfunction "
      "initial #1 $display(\"%0d\", x); endmodule\n",
      "2\n");
}

TEST(SubroutineCallBinding, TheSectionsExample4BindsToTheFirstPackage) {
  ExpectOutput(
      "package p; function int f(); return 1; endfunction endpackage\n"
      "package p2; function int f(); return 2; endfunction endpackage\n"
      "module top; import p::*; int x; if (1) begin : b initial x = f(); "
      "end import p2::*; initial #1 $display(\"%0d\", x); endmodule\n",
      "1\n");
}

TEST(ExplicitImportBinding, ImportedLiteralsMakeTheSectionsTop1Legal) {
  ExpectOutput(
      "package p; typedef enum { FALSE, TRUE } bool_t; endpackage\n"
      "package q; typedef enum { ORIGINAL, FALSE } teeth_t; endpackage\n"
      "module top; import p::*; import q::teeth_t, q::ORIGINAL, q::FALSE; "
      "teeth_t myteeth; initial begin myteeth = FALSE; "
      "$display(\"%0d\", myteeth); end endmodule\n",
      "1\n");
}

constexpr const char* kVal =
    "package pkg; parameter int VAL = 99; endpackage\n"
    "package pkg2; parameter int VAL = 77; endpackage\n";

TEST(PackageScopeReference, AnElementBelowTheFirstIndexOfAScopedArrayIsRead) {
  ExpectOutput(
      "int um [2][2] = '{'{7, 8}, '{9, 10}};\n"
      "package pk;\n"
      "  int m [2][3] = '{'{1, 2, 3}, '{4, 5, 6}};\n"
      "  int c [2][2][2] = '{'{'{1, 2}, '{3, 4}}, '{'{5, 6}, '{7, 8}}};\n"
      "endpackage\n"
      "module top;\n"
      "  int um [2][2];\n"
      "  int i = 1;\n"
      "  int s [2];\n"
      "  initial begin\n"
      "    s = pk::m[1][1:2];\n"
      "    $display(\"%0d %0d %0d %0d %0d\", pk::m[1][2], pk::m[0][1],\n"
      "        pk::m[i][0], pk::c[1][0][1], pk::c[0][1][0]);\n"
      "    $display(\"%0d %0d %0d %0d\", s[0], s[1], $unit::um[1][0],\n"
      "        um[1][0]);\n"
      "  end\n"
      "endmodule\n",
      "6 2 4 6 3\n5 6 9 0\n");
}

TEST(PackageScopeReference,
     AnElementBelowTheFirstIndexOfAScopedArrayIsWritten) {
  ExpectOutput(
      "int um [2][2];\n"
      "package pk;\n"
      "  int m [2][3];\n"
      "  int c [2][2][2];\n"
      "endpackage\n"
      "module top;\n"
      "  import pk::c;\n"
      "  int um [2][2];\n"
      "  int i = 1;\n"
      "  initial begin\n"
      "    pk::m[1][2] = 9; pk::m[i][0] = 7; pk::m[0][1] <= 8;\n"
      "    pk::m[1][1] = 1; pk::m[1][1] += 4;\n"
      "    pk::c[1][0][1] = 6;\n"
      "    $unit::um[1][0] = 5; um[1][0] = 3;\n"
      "    #1;\n"
      "    $display(\"%0d %0d %0d %0d %0d\", pk::m[1][2], pk::m[1][0],\n"
      "        pk::m[0][1], pk::m[1][1], pk::m[0][2]);\n"
      "    $display(\"%0d %0d %0d\", c[1][0][1], $unit::um[1][0],\n"
      "        um[1][0]);\n"
      "  end\n"
      "endmodule\n",
      "9 7 8 5 0\n6 5 3\n");
}

TEST(PackageScopeReference, ASelectWithinAScopedVariablesElementIsWritten) {
  ExpectOutput(
      "package pk;\n"
      "  logic [3:0][7:0] v;\n"
      "  logic [99:0] w [2];\n"
      "  string s [2];\n"
      "endpackage\n"
      "module top;\n"
      "  initial begin\n"
      "    pk::v = '0; pk::v[1][2] = 1'b1; pk::v[2][7:4] = 4'hA;\n"
      "    pk::v[3][0] <= 1'b1;\n"
      "    pk::w[1] = '0; pk::w[1][80:77] = 4'hF;\n"
      "    pk::s[1] = \"abc\"; pk::s[1][0] = \"x\";\n"
      "    #1;\n"
      "    $display(\"%h %h %s\", pk::v, pk::w[1], pk::s[1]);\n"
      "  end\n"
      "endmodule\n",
      "01a00400 00001e0000000000000000000 xbc\n");
}

TEST(ImportIntoADesignElement, AnInterfaceProgramAndChecker) {
  for (const auto& [kImportText, kValue] :
       {std::pair<const char*, const char*>{"import pkg::*;", "99\n"},
        {"import pkg2::VAL;", "77\n"}}) {
    const std::string kImport(kImportText);
    ExpectOutput(kVal + ("interface ifc; " + kImport +
                         " int x = VAL; endinterface\n"
                         "module top; ifc i(); "
                         "initial #1 $display(\"%0d\", i.x); endmodule\n"),
                 kValue);
    ExpectOutput(kVal + ("program pg; " + kImport +
                         " int x; initial begin x = VAL; "
                         "$display(\"%0d\", x); end endprogram\n"
                         "module top; pg u(); endmodule\n"),
                 kValue);
    ExpectOutput(kVal + ("checker chk; " + kImport +
                         " int x = VAL; final $display(\"%0d\", x); "
                         "endchecker\n"
                         "module top; chk c(); endmodule\n"),
                 kValue);
  }
}

TEST(LocalNameHidingAWildcardName, EachDeclarationHidesAnEnumerationConstant) {
  struct ImportPlace {
    const char* unit;
    const char* header;
    const char* body;
  };
  for (const auto& [kUnit, kHeader, kBody] :
       {ImportPlace{"", " import pk::*;", ""},
        {"import pk::*;\n", "", ""},
        {"", "", "import pk::*;\n"}}) {
    ExpectOutput(
        std::string("package pk;\n"
                    "  typedef enum { P = 1, H, W, V, F } u_t;\n"
                    "endpackage\n") +
            kUnit + "module sub" + kHeader +
            " #(parameter int H = 20) (input wire [7:0] W);\n" + kBody +
            "  localparam int P = 10;\n"
            "  int V = 40;\n"
            "  function int F(); return 50; endfunction\n"
            "  u_t u = u_t'(1);\n"
            "  initial #1 begin\n"
            "    $display(\"%0d %0d %0d %0d %0d\", P, H, W, V, F());\n"
            "    $display(\"%0d %s %0d\", u.next(), u.name(), pk::W);\n"
            "  end\n"
            "endmodule\n"
            "module top;\n"
            "  wire [7:0] w = 30;\n"
            "  sub s(w);\n"
            "endmodule\n",
        "10 20 30 40 50\n2 P 3\n");
  }
}

TEST(ImportIntoADesignElement, ItsImportedNameHidesTheUnitsConstant) {
  for (const char* declared : {"parameter int B = 4;", "enum { B = 4 } k;"}) {
    ExpectOutput(
        "enum { B = 9, C } e;\n"
        "package pk; " +
            std::string(declared) +
            " endpackage\n"
            "module top;\n"
            "  import pk::*;\n"
            "  initial $display(\"%0d %0d\", B, C);\n"
            "endmodule\n",
        "4 10\n");
  }
}

TEST(ExplicitImportBinding, AConstantTheUnitsWildcardOffersTooStaysVisible) {
  ExpectOutput(
      "package p; typedef enum { PA = 6, PB } pe; endpackage\n"
      "import p::*;\n"
      "module top;\n"
      "  import p::PA;\n"
      "  initial begin\n"
      "    enum { X = PA, Y } k;\n"
      "    $display(\"%0d %0d\", X, Y);\n"
      "  end\n"
      "endmodule\n",
      "6 7\n");
}

}  // namespace
