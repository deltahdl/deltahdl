#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

void ExpectOutput(const std::string& src, const std::string& expected) {
  SCOPED_TRACE(src);
  SimFixture f;
  EXPECT_EQ(RunCaptureThroughFinals(ElaborateSrc, src, f), expected);
  EXPECT_FALSE(f.diag.HasErrors());
}

constexpr const char* kTwoPackages =
    "package p1;\n"
    "  int x = 1;\n"
    "  parameter int C = 1;\n"
    "  function int f(); return 1; endfunction\n"
    "  task t(output int o); o = 1; endtask\n"
    "endpackage\n"
    "package p2;\n"
    "  int x = 2;\n"
    "  parameter int C = 2;\n"
    "  function int f(); return 2; endfunction\n"
    "  task t(output int o); o = 2; endtask\n"
    "endpackage\n";

constexpr const char* kFirstImporter =
    "module first; import p1::*; int r;\n"
    "  initial begin t(r); $display(\"%0d %0d\", f(), r); end\n"
    "endmodule\n";

void ExpectSecondImporterCallsItsOwn(const std::string& importer,
                                     const std::string& instance) {
  std::string src = kTwoPackages;
  src += kFirstImporter;
  src += importer;
  src += "module top; first a();";
  src += instance;
  src += " endmodule\n";
  ExpectOutput(src, "1 1\n2 2\n");
}

constexpr const char* kCallsBoth =
    " int r; initial #1 begin t(r); $display(\"%0d %0d\", f(), r); end ";

TEST(SubroutineImportedByEachScope, AModulesExplicitImport) {
  ExpectSecondImporterCallsItsOwn(
      std::string("module second; import p2::f; import p2::t;") + kCallsBoth +
          "endmodule\n",
      " second b();");
}

TEST(SubroutineImportedByEachScope, AModulesWildcardImport) {
  ExpectSecondImporterCallsItsOwn(
      std::string("module second; import p2::*;") + kCallsBoth + "endmodule\n",
      " second b();");
}

TEST(SubroutineImportedByEachScope, AnInterfacesImport) {
  ExpectSecondImporterCallsItsOwn(
      std::string("interface second; import p2::*;") + kCallsBoth +
          "endinterface\n",
      " second b();");
}

TEST(SubroutineImportedByEachScope, AProgramsImport) {
  ExpectSecondImporterCallsItsOwn(std::string("program second; import p2::*;") +
                                      kCallsBoth + "endprogram\n",
                                  " second b();");
}

TEST(SubroutineImportedByEachScope, AGenerateBlocksImport) {
  for (const char* import : {"import p2::*;", "import p2::f;"}) {
    ExpectSecondImporterCallsItsOwn(
        "", std::string(" if (1) begin : g ") + import +
                " initial #1 $display(\"%0d %0d\", f(), f()); end");
  }
}

TEST(SubroutineImportedByEachScope, DISABLED_AGenerateBlocksImportedTask) {
  ExpectSecondImporterCallsItsOwn(
      "", std::string(" if (1) begin : g import p2::*;") + kCallsBoth + "end");
}

TEST(SubroutineImportedByEachScope, AnImportInAModulesHeader) {
  ExpectSecondImporterCallsItsOwn(
      std::string("module second import p2::*; ();") + kCallsBoth +
          "endmodule\n",
      " second b();");
}

TEST(SubroutineImportedByEachScope, ANameHandedOnByAnExport) {
  ExpectSecondImporterCallsItsOwn(
      std::string("package p3; import p2::*; export p2::f, p2::t; "
                  "endpackage\n"
                  "module second; import p3::*;") +
          kCallsBoth + "endmodule\n",
      " second b();");
}

TEST(SubroutineImportedByEachScope, ACallInTheImportersOwnFunction) {
  ExpectSecondImporterCallsItsOwn(
      "module second; import p2::*; int r;\n"
      "  function int through(); return f(); endfunction\n"
      "  task both(); t(r); $display(\"%0d %0d\", through(), r); endtask\n"
      "  initial #1 both();\n"
      "endmodule\n",
      " second b();");
}

TEST(SubroutineImportedByEachScope, ACallInAClassAndInAnAssignment) {
  ExpectSecondImporterCallsItsOwn(
      "module second; import p2::*; int w; assign w = f();\n"
      "  class c; function int m(); return f(); endfunction endclass\n"
      "  c h;\n"
      "  initial #1 begin h = new; $display(\"%0d %0d\", h.m(), w); end\n"
      "endmodule\n",
      " second b();");
}

TEST(SubroutineImportedByEachScope, AModulesOwnFunctionLeavesTheImportAlone) {
  ExpectOutput(std::string(kTwoPackages) +
                   "module own; function int f(); return 3; endfunction\n"
                   "  initial #1 $display(\"%0d\", f());\n"
                   "endmodule\n"
                   "module user; import p2::*;\n"
                   "  initial #2 $display(\"%0d\", f());\n"
                   "endmodule\n"
                   "module top; user u(); own o(); endmodule\n",
               "3\n2\n");
}

constexpr const char* kTypedPackages =
    "package p1;\n"
    "  typedef enum int {A = 1} e;\n"
    "  function e en(); return A; endfunction\n"
    "  function logic [0:3] bits(); return 4'b1000; endfunction\n"
    "  function void copy(input int a, output int b); b = a; endfunction\n"
    "endpackage\n"
    "package p2;\n"
    "  typedef enum int {B = 1} e;\n"
    "  function e en(); return B; endfunction\n"
    "  function logic [3:0] bits(); return 4'b1000; endfunction\n"
    "  function void copy(output int a, input int b); a = b; endfunction\n"
    "endpackage\n"
    "module first; import p1::*; int i = 5, o; always_comb copy(i, o);\n"
    "  initial #1 $display(\"%s %b %0d\", en().name(), bits()[0], o);\n"
    "endmodule\n";

TEST(SubroutineImportedByEachScope, TheResultHasTheTypeOfItsOwnDeclaration) {
  ExpectOutput(std::string(kTypedPackages) +
                   "module second; import p2::*;\n"
                   "  initial #2 $display(\"%s %b\", en().name(), "
                   "bits()[0]);\n"
                   "endmodule\n"
                   "module top; first a(); second b(); endmodule\n",
               "A 1 5\nB 0\n");
}

TEST(SubroutineImportedByEachScope, AnAlwaysCombWaitsOnItsOwnInputs) {
  ExpectOutput(std::string(kTypedPackages) +
                   "module second; import p2::*; int i = 5, o;\n"
                   "  always_comb copy(o, i);\n"
                   "  initial begin #2 i = 6; #1 $display(\"%0d\", o); end\n"
                   "endmodule\n"
                   "module top; first a(); second b(); endmodule\n",
               "A 1 5\n6\n");
}

void ExpectModulesImportFirst(const std::string& unit_import,
                              const std::string& module_import,
                              const std::string& read) {
  ExpectOutput(std::string(kTwoPackages) + unit_import + "\nmodule own; " +
                   module_import + " initial $display(\"%0d\", " + read +
                   "); endmodule\n"
                   "module none; initial #1 $display(\"%0d\", " +
                   read +
                   "); endmodule\n"
                   "module top; own a(); none b(); endmodule\n",
               "1\n2\n");
}

TEST(ImportAheadOfTheCompilationUnits, AVariable) {
  ExpectModulesImportFirst("import p2::*;", "import p1::*;", "x");
  ExpectModulesImportFirst("import p2::x;", "import p1::*;", "x");
  ExpectModulesImportFirst("import p2::x;", "import p1::x;", "x");
  ExpectModulesImportFirst("import p2::*;", "import p1::x;", "x");
}

TEST(ImportAheadOfTheCompilationUnits, AParameter) {
  ExpectModulesImportFirst("import p2::*;", "import p1::*;", "C");
  ExpectModulesImportFirst("import p2::C;", "import p1::*;", "C");
}

TEST(ImportAheadOfTheCompilationUnits, AFunction) {
  ExpectModulesImportFirst("import p2::*;", "import p1::*;", "f()");
  ExpectModulesImportFirst("import p2::f;", "import p1::*;", "f()");
  ExpectModulesImportFirst("import p2::f;", "import p1::f;", "f()");
}

TEST(ImportAheadOfTheCompilationUnits, AUnitFunctionCallsTheUnitsImport) {
  ExpectOutput(std::string(kTwoPackages) +
                   "import p2::*;\n"
                   "function int through(); return f(); endfunction\n"
                   "module top; function int f(); return 3; endfunction\n"
                   "  initial $display(\"%0d %0d\", through(), f());\n"
                   "endmodule\n",
               "2 3\n");
}

}  // namespace
