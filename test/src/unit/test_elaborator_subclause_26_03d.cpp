#include <gtest/gtest.h>

#include <string>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "helpers_rtlir_lookup.h"

namespace {

constexpr const char* kPackages =
    "package p; int v = 1; function int f(); return 1; endfunction "
    "task t(); endtask typedef int T; parameter int K = 3; "
    "typedef enum {A, FALSE} bool_t; endpackage\n"
    "package p2; int v = 2; endpackage\n";

void ExpectRefused(const std::string& src, const std::string& message, int line,
                   const char* subclause) {
  SCOPED_TRACE(src);
  ElabFixture f;
  EXPECT_FALSE(ElabOk(src, f));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message, line, subclause));
}

void ExpectAccepted(const std::string& src) {
  SCOPED_TRACE(src);
  ElabFixture f;
  EXPECT_TRUE(ElabOk(src, f));
  EXPECT_FALSE(f.diag.HasErrors());
}

constexpr const char* kNoPackage =
    "reference to unresolved package or scope 'nopkg'";

TEST(UndeclaredPackageReference, ADataTypeIsReportedEverywhere) {
  for (const char* src :
       {"module top; nopkg::T w; endmodule\n",
        "module top; initial begin nopkg::T w; end endmodule\n",
        "module top(input nopkg::T a); endmodule\n",
        "module top; typedef nopkg::T U; endmodule\n",
        "module top; function void f(nopkg::T a); endfunction endmodule\n",
        "module top; nopkg::C::T w; endmodule\n",
        "module top; struct packed { nopkg::T m; } s; endmodule\n",
        "module top; int x; initial x = nopkg::T'(1); endmodule\n",
        "class C; nopkg::T w; endclass\nmodule top; endmodule\n",
        "package q; nopkg::T w; endpackage\nmodule top; endmodule\n",
        "nopkg::T w;\nmodule top; endmodule\n"}) {
    ExpectRefused(src, kNoPackage, 1, "26.3");
  }
  ExpectRefused(
      "module m #(type T = int); endmodule\n"
      "module top; m #(.T(nopkg::T)) u(); endmodule\n",
      kNoPackage, 2, "26.3");
}

TEST(UndeclaredPackageReference, AValueIsReportedWhereverItIsWritten) {
  for (const char* src :
       {"module top; int a [nopkg::N]; endmodule\n",
        "module top; int a [nopkg#(3)::N]; endmodule\n",
        "module top; logic [nopkg::N:0] b; endmodule\n",
        "module top; logic [nopkg#(3)::N:0] b; endmodule\n",
        "module top; wire [nopkg::N:0] w; endmodule\n",
        "module top; wire #(nopkg::D) w; endmodule\n",
        "module top; localparam int Q = nopkg::N; endmodule\n",
        "module top; localparam int Q = nopkg#(3)::N; endmodule\n",
        "module top #(parameter int P = nopkg::N); endmodule\n",
        "module top; if (nopkg::N) begin : g end endmodule\n",
        "module top; case (nopkg::N) 0: begin : g end endcase endmodule\n",
        "module top; for (genvar i = 0; i < nopkg::N; i++) begin : g end "
        "endmodule\n",
        "module top; int x = nopkg::N; endmodule\n",
        "module top; int x; assign #(nopkg::D) x = 1; endmodule\n",
        "module top; int x; initial if (nopkg::N) x = 1; endmodule\n",
        "module top; initial nopkg::v = 1; endmodule\n",
        "module top; initial $display(\"%0d\", nopkg::v); endmodule\n",
        "module top; initial $display(\"%0d\", nopkg::v + 1); endmodule\n",
        "module top; int x; always @(nopkg::e) x = 1; endmodule\n",
        "module top; logic k; a: assert property (@(posedge k) nopkg::N == 1); "
        "endmodule\n",
        "module top; int x; function void f(); x = nopkg::N; endfunction "
        "endmodule\n",
        "module top; int x; task t(); #(nopkg::D) x = 1; endtask endmodule\n",
        "module top; int x; if (1) begin : g initial x = nopkg::N; end "
        "endmodule\n",
        "module top; if (1) begin : g int a [nopkg::N]; end endmodule\n",
        "module top; m #(nopkg::N) u(); endmodule\n"
        "module m #(int P = 1); endmodule\n",
        "module top; m u(nopkg::v); endmodule\n"
        "module m(input logic [7:0] p); endmodule\n",
        "interface ifc; wire w; assign w = nopkg::N; endinterface\n"
        "module top; ifc i(); endmodule\n",
        "program pg; int a [nopkg::N]; endprogram\nmodule top; endmodule\n",
        "checker ck; int a [nopkg::N]; endchecker\n"
        "module top; endmodule\n",
        "package q; int a [nopkg::N]; endpackage\nmodule top; endmodule\n",
        "package q; int x; function void f(); x = nopkg::N; endfunction "
        "endpackage\nmodule top; endmodule\n",
        "class C; int a [nopkg::N]; endclass\nmodule top; endmodule\n",
        "class C; int x = nopkg::N; endclass\nmodule top; endmodule\n",
        "class C; int x; function void f(); x = nopkg::N; endfunction "
        "endclass\nmodule top; endmodule\n",
        "int a [nopkg::N];\nmodule top; endmodule\n",
        "localparam int Q = nopkg::N;\nmodule top; endmodule\n",
        "function int f(); return nopkg::N; endfunction\n"
        "module top; endmodule\n"}) {
    ExpectRefused(src, kNoPackage, 1, "26.3");
  }
}

TEST(UndeclaredPackageReference, ANameThatNamesNoScopeIsReported) {
  for (const char* decl : {"int U;", "specparam U = 1;"}) {
    ExpectRefused(std::string("module top; ") + decl +
                      " int x; initial x = U::N; endmodule\n",
                  "reference to unresolved package or scope 'U'", 1, "26.3");
  }
}

TEST(UndeclaredPackageReference, APackageItemNamesNoHierarchicalReference) {
  ElabFixture f;
  EXPECT_FALSE(
      ElabOk("package q; int x; function void f(); x = nopkg::N; endfunction "
             "endpackage\nmodule top; endmodule\n",
             f));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kNoPackage, 1, "26.3"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "package item contains a hierarchical reference",
                             1, "26.2"));
}

TEST(UndeclaredPackageReference, AValueThroughADeclaredScopeIsAccepted) {
  ExpectAccepted(
      "package q; parameter int N = 2; parameter int D = 1; int v; "
      "endpackage\n"
      "class K #(int P = 1); localparam int N = P + 1; endclass\n"
      "module m #(int P = 1); endmodule\n"
      "module top #(parameter int HP = q::N);\n"
      "  int a [q::N];\n"
      "  logic [q::N:0] b;\n"
      "  wire [q::N:0] w;\n"
      "  wire #(q::D) w2;\n"
      "  localparam int Q = q::N;\n"
      "  if (q::N == 2) begin : g int ga [q::N]; end\n"
      "  int x = q::N;\n"
      "  int y;\n"
      "  assign #(q::D) y = 1;\n"
      "  int z;\n"
      "  initial if (q::N == 2) z = 1;\n"
      "  initial q::v = 1;\n"
      "  initial $display(\"%0d\", q::v + 1);\n"
      "  function void f(); z = q::N; endfunction\n"
      "  m #(q::N) u();\n"
      "  int c [K#(3)::N];\n"
      "  localparam int R = K#(3)::N;\n"
      "endmodule\n");
  ExpectAccepted(
      "package q; parameter int N = 2; endpackage\n"
      "package r; int a [q::N]; int x; function void f(); x = q::N; "
      "endfunction endpackage\n"
      "class C; int a [q::N]; int x = q::N; function void f(); x = q::N; "
      "endfunction endclass\n"
      "int ua [q::N];\n"
      "localparam int UQ = q::N;\n"
      "interface ifc; wire [q::N:0] w; endinterface\n"
      "program pg; int a [q::N]; endprogram\n"
      "module top; ifc i(); endmodule\n");
}

TEST(UndeclaredPackageReference, ATypeNameOrCovergroupPrefixIsAccepted) {
  ExpectAccepted(
      "class K; localparam int N = 2; endclass\n"
      "class W #(type T = K); function int f(); return T::N; endfunction "
      "endclass\n"
      "module top;\n"
      "  typedef K kt;\n"
      "  int a [kt::N];\n"
      "  int b;\n"
      "  initial begin typedef K lt; b = lt::N; end\n"
      "  W w;\n"
      "  logic k;\n"
      "  covergroup cg @(posedge k); coverpoint k; endgroup\n"
      "  initial cg::type_option.weight = 2;\n"
      "endmodule\n");
}

TEST(UndeclaredPackageReference, ADeclaredPackagesTypeIsAccepted) {
  ExpectAccepted(
      "package q; typedef logic [3:0] T; endpackage\n"
      "module top(input q::T a); q::T w; typedef q::T U; "
      "function void f(q::T b); endfunction "
      "initial begin q::T l; end endmodule\n");
}

TEST(UndeclaredPackageReference, ACallStatementIsReported) {
  for (const char* src :
       {"module top; initial nopkg::f(); endmodule\n",
        "module top; initial void'(nopkg::f()); endmodule\n",
        "class C; function void g(); nopkg::f(); endfunction endclass\n"
        "module top; endmodule\n"}) {
    ExpectRefused(src, kNoPackage, 1, "26.3");
  }
}

TEST(UndeclaredPackageReference, ACallInAnExpressionIsReported) {
  ExpectRefused("module top; int x; initial x = nopkg::g(); endmodule\n",
                kNoPackage, 1, "26.3");
}

TEST(ShadowedImportConstant,
     DISABLED_AVariableOrNetShadowingAParameterIsNoConstant) {
  for (const char* decl : {"int V = 7;", "wire [7:0] V = 7;"}) {
    ExpectRefused(std::string("package pk; parameter int V = 1; endpackage\n"
                              "module top; import pk::*; ") +
                      decl + " localparam int L = V; endmodule\n",
                  "localparam 'L' initializer is not a constant expression", 2,
                  "6.20.4");
  }
}

constexpr const char* kClaimed =
    "declaration of 'c' follows a reference resolved through a wildcard "
    "package import";
constexpr const char* kClaimingPackage = "package q; int c = 1; endpackage\n";

TEST(DeclarationAfterWildcardClaim, IsReportedInEachDesignElementScope) {
  for (const char* src :
       {"interface ifc; import q::*; int d = c; int c; endinterface\n"
        "module top; ifc i(); endmodule\n",
        "program pg; import q::*; int d = c; int c; endprogram\n"
        "module top; pg u(); endmodule\n",
        "module top; function automatic int f(); import q::*; int d = c; "
        "int c; return d; endfunction endmodule\n",
        "module top; if (1) begin : g import q::*; int d = c; int c; end "
        "endmodule\n"}) {
    ExpectRefused(std::string(kClaimingPackage) + src, kClaimed, 2, "26.3");
  }
}

TEST(DeclarationAfterWildcardClaim, DISABLED_IsReportedInAPackageAndTheUnit) {
  for (const char* src :
       {"package r; import q::*; int d = c; int c; endpackage\n",
        "import q::*; int d = c; int c;\n"}) {
    ExpectRefused(std::string(kClaimingPackage) + src, kClaimed, 2, "26.3");
  }
}

TEST(DeclarationAfterWildcardClaim, IsReportedInABeginEndBlock) {
  ExpectRefused(std::string(kClaimingPackage) +
                    "module top; initial begin import q::*; automatic int d = "
                    "c; int c; end endmodule\n",
                kClaimed, 2, "26.3");
}

std::string AProceduralCheckerThen(const char* connections,
                                   const char* declaration) {
  return std::string(
             "package q; int c = 1; endpackage checker k(logic clk, int c); "
             "endchecker\nmodule top; import q::*; logic clk; "
             "always @(posedge clk) k u(") +
         connections + "); " + declaration + " endmodule\n";
}

TEST(DeclarationAfterWildcardClaim, AProceduralCheckersConnectionIsAReference) {
  for (const char* connections : {"clk, c", ".clk(clk), .c(c)", ".clk, .c"}) {
    SCOPED_TRACE(connections);
    ExpectRefused(AProceduralCheckerThen(connections, "int c;"), kClaimed, 2,
                  "26.3");
    ExpectAccepted(AProceduralCheckerThen(connections, "int d = c;"));
  }
}

TEST(DeclarationAfterWildcardClaim, ADeclarationBeforeTheReferenceIsAccepted) {
  for (const char* src :
       {"package r; import q::*; int c; int d = c; endpackage\n",
        "import q::*; int c; int d = c;\n",
        "module top; initial begin import q::*; int c; automatic int d = c; "
        "end endmodule\n"}) {
    ExpectAccepted(std::string(kClaimingPackage) + src);
  }
}

std::string InScope(const char* scope, const std::string& items) {
  const std::string kName(scope);
  if (kName == "unit") return items + "\nmodule top; endmodule\n";
  if (kName == "generate") {
    return "module top; if (1) begin : g " + items + " end endmodule\n";
  }
  const std::string kTop =
      kName == "package" ? "" : "module top; s u(); endmodule\n";
  return kName + " s; " + items + " end" + kName + "\n" + kTop;
}

TEST(DeclarationAfterWildcardClaim, ANameABlockOrLoopDeclaresClaimsNothing) {
  for (const char* scope : {"module", "interface", "program", "generate"}) {
    for (const char* body :
         {"initial begin automatic int c = 2; $display(\"%0d\", c); end",
          "initial fork automatic int c = 2; $display(\"%0d\", c); join",
          "int d; initial for (int c = 0; c < 2; c++) d = c;",
          "int a[2]; int d; initial foreach (a[c]) d = c;",
          "function automatic int f(); begin automatic int c = 2; return c; "
          "end endfunction",
          "task automatic t(output int r); begin automatic int c = 2; r = c; "
          "end endtask"}) {
      ExpectAccepted(
          std::string(kClaimingPackage) +
          InScope(scope, std::string("import q::*; ") + body + " int c;"));
    }
  }
}

constexpr const char* kCollides =
    "explicit import of 'p::v' collides with existing declaration of 'v'";
constexpr const char* kConflicts =
    "explicit import of 'p2::v' conflicts with earlier explicit import from "
    "'p'";

TEST(ExplicitImportCollision, InADesignElementOrGenerateBlock) {
  for (const char* scope : {"interface", "program", "checker", "generate"}) {
    ExpectRefused(kPackages + InScope(scope, "int v; import p::v;"), kCollides,
                  3, "26.3");
    ExpectRefused(kPackages + InScope(scope, "import p::v; import p2::v;"),
                  kConflicts, 3, "26.3");
  }
}

TEST(ExplicitImportCollision, DISABLED_InAPackageOrTheUnit) {
  for (const char* scope : {"package", "unit"}) {
    ExpectRefused(kPackages + InScope(scope, "int v; import p::v;"), kCollides,
                  3, "26.3");
    ExpectRefused(kPackages + InScope(scope, "import p::v; import p2::v;"),
                  kConflicts, 3, "26.3");
  }
}

TEST(ExplicitImportCollision, DISABLED_ADeclarationAfterTheImport) {
  for (const char* scope :
       {"interface", "program", "checker", "package", "generate", "unit"}) {
    ExpectRefused(kPackages + InScope(scope, "import p::v; int v;"),
                  "explicit import of 'p::v'", 3, "26.3");
  }
}

TEST(ExplicitImportCollision, DISABLED_EveryKindOfImportedName) {
  for (const char* name : {"t", "T", "K", "FALSE"}) {
    const std::string kName(name);
    std::string src(kPackages);
    src += "module top; import p::";
    src += kName;
    src += "; int ";
    src += kName;
    src += "; endmodule\n";
    ExpectRefused(src, "explicit import of 'p::" + kName + "'", 3, "26.3");
  }
}

TEST(ExplicitImportCollision, DISABLED_InAFunctionOrTaskBody) {
  for (const char* sub : {"function automatic void g(); import p::v; int v; "
                          "endfunction",
                          "task automatic g(); import p::v; int v; endtask"}) {
    ExpectRefused(
        std::string(kPackages) + "module top; " + sub + " endmodule\n",
        "explicit import of 'p::v'", 3, "26.3");
  }
}

TEST(ExplicitImportCollision, AWildcardImportBesideADeclarationIsAccepted) {
  for (const char* scope : {"module", "interface", "program", "checker",
                            "package", "generate", "unit"}) {
    ExpectAccepted(kPackages + InScope(scope, "import p::*; int v;"));
  }
}

TEST(SubroutineCallBinding, DISABLED_ACallBeforeItsOnlyWildcardImport) {
  ExpectRefused(
      "package p; function int f(); return 1; endfunction endpackage\n"
      "module top; int x; initial x = f(); import p::*; endmodule\n",
      "reference to 'f' precedes the wildcard import of package 'p' that "
      "declares it",
      2, "26.3");
}

constexpr const char* kImportingScopes[] = {
    "package a; import other::*; endpackage\n",
    "package a; import other::x; export other::x; endpackage\n",
    "package a; import other::*; export other::*; endpackage\n",
    "package a; function automatic int f(); import other::*; return 0; "
    "endfunction endpackage\n",
    "package a; class C; task t(); import other::*; endtask endclass "
    "endpackage\n",
    "import other::*;\n",
    "import other::x;\n",
    "function automatic int f(); import other::*; return 0; endfunction\n",
    "class C; function int f(); import other::*; return 0; endfunction "
    "endclass\n",
    "class C; class D; function int f(); import other::*; return 0; "
    "endfunction endclass endclass\n",
    "class C; extern function int f(); endclass function int C::f(); "
    "import other::*; return 0; endfunction\n",
    "module m; import other::*; endmodule\n",
    "module m; function automatic int f(); import other::*; return 0; "
    "endfunction endmodule\n",
    "module m; class C; function int f(); import other::*; return 0; "
    "endfunction endclass endmodule\n",
    "module m; if (1) begin : g import other::*; end endmodule\n",
    "module m; initial begin import other::*; end endmodule\n",
    "module m; module n; import other::*; endmodule endmodule\n",
    "module m; logic k; a: assert property (@(posedge k) k) "
    "begin import other::*; end endmodule\n",
    "module m; logic k; a: assert property (@(posedge k) k) else "
    "begin import other::*; end endmodule\n",
    "interface m; import other::*; endinterface\n",
    "program m; import other::*; endprogram\n",
    "checker m; import other::*; endchecker\n",
};

constexpr const char* kOther = "package other; int x; endpackage\n";
constexpr const char* kTopAlone = "module top; endmodule\n";

TEST(ImportOfAnotherPackage, InEveryScopeThePackageComesFirst) {
  for (const char* scope : kImportingScopes) {
    ExpectRefused(std::string(scope) + kOther + kTopAlone,
                  "import from package 'other', which is declared after the "
                  "scope importing it",
                  1, "26.3");
    ExpectRefused(std::string(scope) + kTopAlone,
                  "import from unknown package 'other'", 1, "26.3");
    ExpectAccepted(std::string(kOther) + scope + kTopAlone);
  }
}

TEST(ImportOfAnotherPackage, APackageImportingItselfIsReported) {
  for (const char* src :
       {"package a; int x; import a::*; endpackage\n",
        "package a; int x; import a::x; endpackage\n",
        "package a; int x; function automatic int f(); import a::*; return 0; "
        "endfunction endpackage\n"}) {
    ExpectRefused(std::string(src) + kTopAlone,
                  "package 'a' imports from itself", 1, "26.3");
  }
}

TEST(ImportOfAnotherPackage, AnImportRightAfterThePackageIsAccepted) {
  ExpectAccepted(std::string("package a; int x; endpackage import a::*;\n") +
                 kTopAlone);
}

TEST(ImportOfAnotherPackage, ATypeReferenceIntoThePackageStillElaborates) {
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(
      "package p; import nosuch::*; typedef logic [2:0] t; t v; endpackage\n"
      "module top; var type(p::v) w; endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "import from unknown package 'nosuch'", 1, "26.3"));
  ASSERT_NE(design, nullptr);
  const RtlirVariable* w = FindVar(design, "top", "w");
  ASSERT_NE(w, nullptr);
  EXPECT_EQ(w->width, 3U);
}

TEST(ImportOfALaterPackage, AnImportNamingAModuleIsReported) {
  ExpectRefused(
      "module m; int x; endmodule\n"
      "module top; import m::x; endmodule\n",
      "import from unknown package 'm'", 2, "26.3");
}

TEST(ImportedNameVisibility, AHierarchicalReferenceIntoAnInterfaceIsRefused) {
  ExpectRefused(std::string(kPackages) +
                    "interface ifc; import p::*; endinterface\n"
                    "module top; ifc i(); int y; initial y = i.v; endmodule\n",
                "hierarchical reference 'i.v' targets a name imported into "
                "'ifc' from a package",
                4, "26.3");
}

TEST(ImportedNameVisibility, AGenerateBlocksOwnConstantLeavesTheNameHidden) {
  const std::string kImporting = std::string(kPackages) +
                                 "module sub; import p::K;\n"
                                 "  if (1) begin : g localparam K = 5; end\n"
                                 "endmodule\n";
  ExpectRefused(
      kImporting + "module top; sub u(); int y; initial y = u.K; endmodule\n",
      "hierarchical reference 'u.K' targets a name imported into 'sub' from a "
      "package",
      6, "26.3");
  ExpectAccepted(kImporting +
                 "module top; sub u(); int y; initial y = u.g.K; endmodule\n");
}

TEST(ImportedNameVisibility, DISABLED_AnInterfacePortReferenceIsRefused) {
  ExpectRefused(std::string(kPackages) +
                    "interface ifc; import p::*; endinterface\n"
                    "module m(ifc port); int y; initial y = port.v; "
                    "endmodule\n"
                    "module top; ifc i(); m u(i); endmodule\n",
                "hierarchical reference 'port.v' targets a name imported "
                "into 'ifc' from a package",
                4, "26.3");
}

TEST(NonCallReferenceBinding, DISABLED_TheSectionsTop1LiteralIsPs) {
  ExpectRefused(
      "package p; typedef enum { FALSE, TRUE } bool_t; endpackage\n"
      "package q; typedef enum { ORIGINAL, FALSE } teeth_t; endpackage\n"
      "module top1; import p::*; import q::teeth_t; teeth_t myteeth;\n"
      "  initial myteeth = FALSE; endmodule\n",
      "value of enum type 'bool_t' assigned to enum variable of type "
      "'teeth_t' without cast",
      4, "6.19.3");
}

TEST(NonCallReferenceBinding, DISABLED_ANestedScopeNameHidesAWildcardName) {
  ExpectRefused(
      "package p; int b = 5; endpackage\n"
      "module top; import p::*; if (1) begin : b int z; end int y;\n"
      "  initial y = b; endmodule\n",
      "reference to unresolved identifier 'b'", 3, "23.9");
}

TEST(NonCallReferenceBinding, DISABLED_AReferenceBeforeTheImportIsReported) {
  for (const char* src :
       {"module top; initial begin automatic int y = x; import p::*; end "
        "endmodule\n",
        "module top; function automatic int f(); int y = x; import p::*; "
        "return y; endfunction endmodule\n"}) {
    ExpectRefused(std::string("package p; int x = 1; endpackage\n") + src,
                  "reference to 'x' precedes the wildcard import of package "
                  "'p' that declares it",
                  2, "26.3");
  }
  ExpectRefused(
      "package p; int x = 1; endpackage\n"
      "module top; int y = x; import p::x; endmodule\n",
      "reference to 'x' precedes the", 2, "26.3");
}

constexpr const char* kAmbiguous =
    "reference to 'v' is ambiguous between wildcard imports of packages 'p' "
    "and 'p2'";

TEST(WildcardImportAmbiguity, IsReportedInAnInterfaceOrProgram) {
  for (const char* scope : {"interface", "program"}) {
    ExpectRefused(kPackages + InScope(scope,
                                      "import p::*; import p2::*; "
                                      "int y = v;"),
                  kAmbiguous, 3, "26.3");
  }
}

TEST(WildcardImportAmbiguity, DISABLED_IsReportedInAPackageOrTheUnit) {
  for (const char* scope : {"package", "unit"}) {
    ExpectRefused(kPackages + InScope(scope,
                                      "import p::*; import p2::*; "
                                      "int y = v;"),
                  kAmbiguous, 3, "26.3");
  }
}

TEST(WildcardImportAmbiguity, AnUnreferencedNameOfBothIsAccepted) {
  for (const char* scope : {"interface", "program", "package", "unit"}) {
    ExpectAccepted(kPackages + InScope(scope, "import p::*; import p2::*;"));
  }
}

TEST(WildcardImportAmbiguity, IsReportedInABeginEndBlock) {
  ExpectRefused(std::string(kPackages) +
                    "module top; int y; initial begin import p::*; "
                    "import p2::*; y = v; end endmodule\n",
                kAmbiguous, 3, "26.3");
}

TEST(WildcardImportAmbiguity, ANameOneBlockImportSuppliesIsAccepted) {
  ExpectAccepted(std::string(kPackages) +
                 "module top; int y; initial begin import p::*; "
                 "import p2::*; y = K; end endmodule\n");
}

TEST(DeclarationAfterWildcardClaim, IsReportedAfterAUseOutsideAnExpression) {
  for (const char* src :
       {"module u(input var int v); endmodule module top; import q::*; "
        "u i(c); int c; endmodule\n",
        "module top; import q::*; wire w; buf (w, c); int c; endmodule\n",
        "module top; import q::*; initial @(c) ; int c; endmodule\n",
        "module top; import q::*; int x; initial void'(std::randomize(x) with "
        "{ x dist {c := 1}; }); int c; endmodule\n",
        "module top; import q::*; logic k; "
        "a: assert property (@(posedge k) c == 1); int c; endmodule\n"}) {
    ExpectRefused(std::string(kClaimingPackage) + src, kClaimed, 2, "26.3");
  }
}

TEST(SubroutineCallBinding, ACallAboveTheModulesOwnForeignImport) {
  ExpectAccepted(
      "package q; function int abs(int a); return 9; endfunction endpackage\n"
      "module top; import q::*; initial $display(\"%0d\", abs(-2)); "
      "import \"DPI-C\" function int abs(int a); endmodule\n");
}

}  // namespace
