#include <gtest/gtest.h>

#include <initializer_list>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(SuperElaboration, SuperInDerivedMethodOk) {
  EXPECT_TRUE(
      ElabOk("class Packet;\n"
             "  integer value;\n"
             "  function integer delay();\n"
             "    delay = value * value;\n"
             "  endfunction\n"
             "endclass\n"
             "class LinkedPacket extends Packet;\n"
             "  integer value;\n"
             "  function integer delay();\n"
             "    delay = super.delay() + value * super.value;\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "  LinkedPacket lp;\n"
             "endmodule\n"));
}

TEST(SuperElaboration, SuperInModuleBlockError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  initial begin\n"
      "    automatic int x;\n"
      "    x = super.val;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "'this' has no object to refer to outside a non-static class method", 2,
      "8.11"));
}

TEST(SuperElaboration, SuperInStaticMethodError) {
  ElabFixture f;
  ElaborateSrc(
      "class Base;\n"
      "  int x;\n"
      "endclass\n"
      "class Derived extends Base;\n"
      "  static function int get_x();\n"
      "    return super.x;\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Derived d;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "'this' and 'super' shall not be used in a static method", 5, "8.10"));
}

TEST(SuperElaboration, SuperOutsideASubclassNames8_15) {
  ElabFixture f;
  ElaborateSrc(
      "class Base;\n"
      "  int x;\n"
      "  function int get();\n"
      "    return super.x;\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Base b;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'super' shall only be used in a derived class", 3,
                            "8.15"));
}

TEST(SuperElaboration, SuperAccessInheritedMemberOk) {
  EXPECT_TRUE(
      ElabOk("class Base;\n"
             "  int x;\n"
             "endclass\n"
             "class Derived extends Base;\n"
             "  function int get_x();\n"
             "    return super.x;\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "  Derived d;\n"
             "endmodule\n"));
}

TEST(SuperElaboration, SuperPropertyWriteInDerivedOk) {
  EXPECT_TRUE(
      ElabOk("class Base;\n"
             "  int x;\n"
             "endclass\n"
             "class Derived extends Base;\n"
             "  int x;\n"
             "  function void set();\n"
             "    super.x = 10;\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "  Derived d;\n"
             "endmodule\n"));
}

TEST(SuperElaboration, SuperNewMustBeFirstStatementError) {
  ElabFixture f;
  ElaborateSrc(
      "class Base;\n"
      "  function new();\n"
      "  endfunction\n"
      "endclass\n"
      "class Derived extends Base;\n"
      "  int y;\n"
      "  function new();\n"
      "    y = 1;\n"
      "    super.new();\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Derived d;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "super.new() does not open the constructor, and no "
                            "executable statement may come before it",
                            9, "8.17"));
}

TEST(SuperElaboration, SuperNewFirstStatementOk) {
  EXPECT_TRUE(
      ElabOk("class Base;\n"
             "  function new();\n"
             "  endfunction\n"
             "endclass\n"
             "class Derived extends Base;\n"
             "  int y;\n"
             "  function new();\n"
             "    super.new();\n"
             "    y = 1;\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "  Derived d;\n"
             "endmodule\n"));
}

TEST(SuperElaboration, SuperNewInsideConditionalError) {
  ElabFixture f;
  ElaborateSrc(
      "class Base;\n"
      "  function new();\n"
      "  endfunction\n"
      "endclass\n"
      "class Derived extends Base;\n"
      "  int y;\n"
      "  function new();\n"
      "    if (y == 0) super.new();\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Derived d;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "super.new() does not open the constructor, and no "
                            "executable statement may come before it",
                            8, "8.17"));
}

TEST(SuperElaboration, SuperValueParamNotConstantError) {
  ElabFixture f;
  ElaborateSrc(
      "class Base #(parameter int P = 4);\n"
      "endclass\n"
      "class Derived extends Base;\n"
      "  function int f();\n"
      "    static int s = super.P;\n"
      "    return s;\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Derived d;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "expression using 'super' to access base class "
                            "value parameter 'P' is not a constant expression",
                            5, "8.15"));
}

TEST(SuperElaboration, SuperLocalValueParamNotConstantError) {
  ElabFixture f;
  ElaborateSrc(
      "class Base;\n"
      "  localparam int LP = 4;\n"
      "endclass\n"
      "class Derived extends Base;\n"
      "  function int f();\n"
      "    static int s = super.LP;\n"
      "    return s;\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Derived d;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "expression using 'super' to access base class local value "
                    "parameter 'LP' is not a constant expression",
                    6, "8.15"));
}

TEST(SuperElaboration, SuperValueParamInUnpackedDimensionNames8_15) {
  ElabFixture f;
  ElaborateSrc(
      "class Base #(parameter int P = 4);\n"
      "endclass\n"
      "class Derived extends Base;\n"
      "  function int f();\n"
      "    int a[super.P];\n"
      "    return 0;\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Derived d;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "expression using 'super' to access base class "
                            "value parameter 'P' is not a constant expression",
                            5, "8.15"));
}

TEST(SuperElaboration, SuperValueParamOutsideConstantContextOk) {
  EXPECT_TRUE(
      ElabOk("class Base #(parameter int P = 4);\n"
             "endclass\n"
             "class Derived extends Base;\n"
             "  function int get_p();\n"
             "    return super.P;\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "  Derived d;\n"
             "endmodule\n"));
}

TEST(SuperElaboration, StaticInitConstantOk) {
  EXPECT_TRUE(
      ElabOk("class Base #(parameter int P = 4);\n"
             "endclass\n"
             "class Derived extends Base;\n"
             "  function int f();\n"
             "    static int s = 4;\n"
             "    return s;\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "  Derived d;\n"
             "endmodule\n"));
}

TEST(SuperElaboration, SuperValueParamInAForkArmDeclarationNames8_15) {
  ElabFixture f;
  ElaborateSrc(
      "class Base #(parameter int P = 4);\n"
      "endclass\n"
      "class Derived extends Base;\n"
      "  function int f();\n"
      "    fork\n"
      "      int a[super.P];\n"
      "    join_none\n"
      "    return 0;\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Derived d;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "expression using 'super' to access base class "
                            "value parameter 'P' is not a constant expression",
                            6, "8.15"));
}

TEST(SuperElaboration, SuperValueParamInAnAssertionPassStmtNames8_15) {
  ElabFixture f;
  ElaborateSrc(
      "class Base #(parameter int P = 4);\n"
      "endclass\n"
      "class Derived extends Base;\n"
      "  function int f();\n"
      "    assert (1) begin\n"
      "      int a[super.P];\n"
      "    end\n"
      "    return 0;\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Derived d;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "expression using 'super' to access base class "
                            "value parameter 'P' is not a constant expression",
                            6, "8.15"));
}

TEST(SuperElaboration, SuperValueParamInAnAssertionFailStmtNames8_15) {
  ElabFixture f;
  ElaborateSrc(
      "class Base #(parameter int P = 4);\n"
      "endclass\n"
      "class Derived extends Base;\n"
      "  function int f();\n"
      "    assert (1) else begin\n"
      "      int a[super.P];\n"
      "    end\n"
      "    return 0;\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Derived d;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "expression using 'super' to access base class "
                            "value parameter 'P' is not a constant expression",
                            6, "8.15"));
}

TEST(SuperElaboration, SuperValueParamInARandcaseItemNames8_15) {
  ElabFixture f;
  ElaborateSrc(
      "class Base #(parameter int P = 4);\n"
      "endclass\n"
      "class Derived extends Base;\n"
      "  function int f();\n"
      "    randcase\n"
      "      1 : begin\n"
      "        int a[super.P];\n"
      "      end\n"
      "    endcase\n"
      "    return 0;\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Derived d;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "expression using 'super' to access base class "
                            "value parameter 'P' is not a constant expression",
                            7, "8.15"));
}

TEST(SuperElaboration, SuperValueParamInARandsequenceCodeBlockNames8_15) {
  ElabFixture f;
  ElaborateSrc(
      "class Base #(parameter int P = 4);\n"
      "endclass\n"
      "class Derived extends Base;\n"
      "  function int f();\n"
      "    randsequence(main)\n"
      "      main : { int a[super.P]; };\n"
      "    endsequence\n"
      "    return 0;\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Derived d;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "expression using 'super' to access base class "
                            "value parameter 'P' is not a constant expression",
                            6, "8.15"));
}

TEST(SuperElaboration, SuperValueParamInARandsequenceWeightCodeBlockNames8_15) {
  ElabFixture f;
  ElaborateSrc(
      "class Base #(parameter int P = 4);\n"
      "endclass\n"
      "class Derived extends Base;\n"
      "  function int f();\n"
      "    randsequence(main)\n"
      "      main : alt := 5 { int a[super.P]; };\n"
      "      alt : { ; };\n"
      "    endsequence\n"
      "    return 0;\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Derived d;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "expression using 'super' to access base class "
                            "value parameter 'P' is not a constant expression",
                            6, "8.15"));
}

TEST(SuperElaboration, SuperInAForkArmOutsideASubclassNames8_15) {
  ElabFixture f;
  ElaborateSrc(
      "class Base;\n"
      "  int x;\n"
      "  int i;\n"
      "  function void f();\n"
      "    fork\n"
      "      x = super.x;\n"
      "    join_none\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Base b;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'super' shall only be used in a derived class", 4,
                            "8.15"));
}

TEST(SuperElaboration, SuperInAForInitializationOutsideASubclassNames8_15) {
  ElabFixture f;
  ElaborateSrc(
      "class Base;\n"
      "  int x;\n"
      "  int i;\n"
      "  function void f();\n"
      "    for (i = super.x; i < 2; i = i + 1) ;\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Base b;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'super' shall only be used in a derived class", 4,
                            "8.15"));
}

TEST(SuperElaboration, SuperInAForStepOutsideASubclassNames8_15) {
  ElabFixture f;
  ElaborateSrc(
      "class Base;\n"
      "  int x;\n"
      "  int i;\n"
      "  function void f();\n"
      "    for (i = 0; i < 2; i = super.x) ;\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Base b;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'super' shall only be used in a derived class", 4,
                            "8.15"));
}

TEST(SuperElaboration, SuperInAnAssertionPassStmtOutsideASubclassNames8_15) {
  ElabFixture f;
  ElaborateSrc(
      "class Base;\n"
      "  int x;\n"
      "  int i;\n"
      "  function void f();\n"
      "    assert (1) x = super.x;\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Base b;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'super' shall only be used in a derived class", 4,
                            "8.15"));
}
TEST(SuperElaboration, SuperInAnAssertionFailStmtOutsideASubclassNames8_15) {
  ElabFixture f;
  ElaborateSrc(
      "class Base;\n"
      "  int x;\n"
      "  int i;\n"
      "  function void f();\n"
      "    assert (1) else x = super.x;\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Base b;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'super' shall only be used in a derived class", 4,
                            "8.15"));
}

TEST(SuperElaboration, SuperInARandcaseItemOutsideASubclassNames8_15) {
  ElabFixture f;
  ElaborateSrc(
      "class Base;\n"
      "  int x;\n"
      "  int i;\n"
      "  function void f();\n"
      "    randcase\n"
      "      1 : x = super.x;\n"
      "    endcase\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Base b;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'super' shall only be used in a derived class", 4,
                            "8.15"));
}

TEST(SuperElaboration, SuperInARandsequenceCodeBlockOutsideASubclassNames8_15) {
  ElabFixture f;
  ElaborateSrc(
      "class Base;\n"
      "  int x;\n"
      "  int i;\n"
      "  function void f();\n"
      "    randsequence(main)\n"
      "      main : { x = super.x; };\n"
      "    endsequence\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Base b;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'super' shall only be used in a derived class", 4,
                            "8.15"));
}

TEST(SuperElaboration, SuperInAModuleClassWithNoBaseIsAnError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  class C;\n"
      "    int k;\n"
      "    function void g(); super.k = 1; endfunction\n"
      "  endclass\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'super' shall only be used in a derived class", 4,
                            "8.15"));
}

TEST(SuperElaboration, SuperValueParamInAMethodArrayDimensionIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class B #(int P = 4);\n"
      "  localparam int LP = 5;\n"
      "endclass\n"
      "class D extends B;\n"
      "  localparam int OWN = 3;\n"
      "  task t();\n"
      "    int a[super.P];\n"
      "    int b[OWN];\n"
      "  endtask\n"
      "  function new();\n"
      "    int c[super.LP];\n"
      "    int d[OWN];\n"
      "  endfunction\n"
      "endclass\n"
      "module m; D d; endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(diags,
                            "expression using 'super' to access base class "
                            "value parameter 'P' is not a constant expression",
                            7, "8.15"));
  EXPECT_TRUE(
      ReportedError(diags,
                    "expression using 'super' to access base class local value "
                    "parameter 'LP' is not a constant expression",
                    11, "8.15"));
  for (const int kLine : {8, 12}) {
    EXPECT_FALSE(ErrorOnLine(diags, kLine)) << kLine;
  }
}

TEST(SuperElaboration,
     DISABLED_SuperValueParamInAnyConstantContextOfAMethodIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class B #(int P = 4);\n"
      "  localparam int LP = 5;\n"
      "endclass\n"
      "class D extends B;\n"
      "  localparam int OWN = 3;\n"
      "  function int f();\n"
      "    localparam int X = super.P;\n"
      "    localparam int Y = OWN;\n"
      "    bit [super.LP-1:0] pk;\n"
      "    bit [OWN-1:0] pk2;\n"
      "    B #(super.P) h;\n"
      "    B #(OWN) h2;\n"
      "    return 0;\n"
      "  endfunction\n"
      "endclass\n"
      "module m; D d; endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  for (const int kLine : {7, 11}) {
    EXPECT_TRUE(
        ReportedError(diags,
                      "expression using 'super' to access base class "
                      "value parameter 'P' is not a constant expression",
                      kLine, "8.15"))
        << kLine;
  }
  EXPECT_TRUE(
      ReportedError(diags,
                    "expression using 'super' to access base class local value "
                    "parameter 'LP' is not a constant expression",
                    9, "8.15"));
  for (const int kLine : {8, 10, 12}) {
    EXPECT_FALSE(ErrorOnLine(diags, kLine)) << kLine;
  }
}

TEST(SuperElaboration, SuperNewAfterAStatementIsReportedInEveryPlace) {
  ElabFixture f;
  ElaborateSrc(
      "class A; function new(); endfunction endclass\n"
      "class C extends A;\n"
      "  int y;\n"
      "  function new(); int k; super.new(); y = k; endfunction\n"
      "endclass\n"
      "class D extends A;\n"
      "  int y;\n"
      "  function new(); y = 1; super.new(); endfunction\n"
      "endclass\n"
      "class E extends A;\n"
      "  int y;\n"
      "  extern function new();\n"
      "endclass\n"
      "function E::new(); y = 2; super.new(); endfunction\n"
      "class F extends A;\n"
      "  function new(); for (int i = 0; i < 1; i++) super.new(); "
      "endfunction\n"
      "endclass\n"
      "module m;\n"
      "  class H extends A; int y; function new(); y = 1; super.new(); "
      "endfunction endclass\n"
      "endmodule\n"
      "package p;\n"
      "  class I extends A; int y; function new(); y = 1; super.new(); "
      "endfunction endclass\n"
      "endpackage\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  for (const int kLine : {8, 14, 16, 19, 22}) {
    EXPECT_TRUE(
        ReportedError(diags,
                      "super.new() does not open the constructor, and no "
                      "executable statement may come before it",
                      kLine, "8.17"))
        << kLine;
  }
  EXPECT_FALSE(ErrorOnLine(diags, 4));
}

TEST(SuperElaboration, ASecondSuperNewCallIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class A; function new(); endfunction endclass\n"
      "class G extends A;\n"
      "  function new();\n"
      "    super.new();\n"
      "    super.new();\n"
      "  endfunction\n"
      "endclass\n"
      "module m; G g; endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(diags,
                            "super.new() does not open the constructor, and no "
                            "executable statement may come before it",
                            5, "8.17"));
  EXPECT_FALSE(ErrorOnLine(diags, 4));
}

TEST(SuperElaboration, DISABLED_SuperNamingAMemberTheBaseLacksIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class A #(int P = 2);\n"
      "  int count;\n"
      "  function void f(); endfunction\n"
      "endclass\n"
      "class B extends A;\n"
      "endclass\n"
      "class C extends B;\n"
      "  int y;\n"
      "  function void g();\n"
      "    y = super.count;\n"
      "    super.f();\n"
      "    y = super.nothere;\n"
      "    super.nofn();\n"
      "    y = super.y;\n"
      "    y = super.P;\n"
      "  endfunction\n"
      "endclass\n"
      "module m; C c; endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(diags, "class 'B' has no member named 'nothere'",
                            12, "8.15"));
  EXPECT_TRUE(
      ReportedError(diags, "class 'B' has no member named 'nofn'", 13, "8.15"));
  EXPECT_TRUE(
      ReportedError(diags, "class 'B' has no member named 'y'", 14, "8.15"));
  for (const int kLine : {10, 11, 15}) {
    EXPECT_FALSE(ErrorOnLine(diags, kLine)) << kLine;
  }
}

std::string CallThroughSuper(std::string_view statement) {
  return "class A;\n"
         "  int a[string];\n"
         "  typedef int r_t[$];\n"
         "  function r_t g(); r_t r; return r; endfunction\n"
         "endclass\n"
         "class B extends A;\n"
         "  int a[int]; string s; int k;\n"
         "  function void f();\n"
         "    " +
         std::string(statement) +
         "\n"
         "  endfunction\n"
         "endclass\n"
         "module t; B b; endmodule\n";
}

TEST(SuperElaboration, ABaseArraysMethodsAreJudgedByItsOwnType) {
  for (const char* allowed : {"void'(super.a.first(s));", "void'(a.first(k));",
                              "void'(super.g().find() with (item > 0));"}) {
    EXPECT_TRUE(ElabOk(CallThroughSuper(allowed))) << allowed;
  }
  struct Wrong {
    const char* statement;
    const char* message;
    const char* subclause;
  };
  constexpr Wrong kWrong[] = {
      {.statement = "void'(super.a.first(k));",
       .message = "traversal method 'first' argument is not assignment "
                  "compatible with the index type",
       .subclause = "7.9.8"},
      {.statement = "void'(a.first(s));",
       .message = "traversal method 'first' argument is not assignment "
                  "compatible with the index type",
       .subclause = "7.9.8"},
      {.statement = "void'(super.g().find());",
       .message = "array locator method 'find' requires a 'with' clause",
       .subclause = "7.12.1"}};
  for (const Wrong& wrong : kWrong) {
    ElabFixture f;
    ElaborateSrc(CallThroughSuper(wrong.statement), f);
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(), wrong.message, 9, wrong.subclause))
        << wrong.statement;
    EXPECT_EQ(f.diag.ErrorCount(), 1u) << wrong.statement;
  }
}

TEST(SuperElaboration, ACallThroughSuperOutsideAClassIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  int n;\n"
      "  initial n = super.f().size();\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "'this' has no object to refer to outside a non-static class method", 3,
      "8.11"));
}

TEST(SuperElaboration, AStaticInitializerWithoutAParameterOfSuperIsAccepted) {
  EXPECT_TRUE(
      ElabOk("typedef struct { int v; } in_t;\n"
             "typedef struct { in_t i; } out_t;\n"
             "class Base;\n"
             "  localparam int LP = 4;\n"
             "  static int count;\n"
             "endclass\n"
             "class Derived extends Base;\n"
             "  static out_t o;\n"
             "  function int f();\n"
             "    static int a = Base::LP;\n"
             "    static int b = o.i.v;\n"
             "    static int c = super.count;\n"
             "    return a + b + c;\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "  Derived d;\n"
             "endmodule\n"));
}

TEST(SuperElaboration, SuperValueParamInsideADimensionOperandNotConstant) {
  ElabFixture f;
  ElaborateSrc(
      "class Base #(parameter int P = 4);\n"
      "endclass\n"
      "class Derived extends Base;\n"
      "  function int f();\n"
      "    int a[{super.P}];\n"
      "    int b[$clog2(super.P)];\n"
      "    return 0;\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Derived d;\n"
      "endmodule\n",
      f);
  for (const int kLine : {5, 6}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "expression using 'super' to access base class "
                              "value parameter 'P' is not a constant "
                              "expression",
                              kLine, "8.15"))
        << kLine;
  }
}

TEST(SuperElaboration, ALocalparamPortTwoLevelsUpIsNoConstantExpression) {
  ElabFixture f;
  ElaborateSrc(
      "class A #(int P = 1, localparam int L = 2); endclass\n"
      "class B extends A;\n"
      "  int x;\n"
      "  localparam int M = 3;\n"
      "  function void f(); endfunction\n"
      "endclass\n"
      "class C extends B;\n"
      "  function int g();\n"
      "    int a[super.L];\n"
      "    return 0;\n"
      "  endfunction\n"
      "endclass\n"
      "module m; endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "expression using 'super' to access base class "
                            "local value parameter 'L' is not a constant "
                            "expression",
                            9, "8.15"));
}

TEST(SuperElaboration, AValueParameterAfterATypeParameterIsNoConstant) {
  ElabFixture f;
  ElaborateSrc(
      "class A #(type T = int, int P = 4); endclass\n"
      "class D extends A;\n"
      "  function int f();\n"
      "    int a[$bits(super.T) + super.P];\n"
      "    return 0;\n"
      "  endfunction\n"
      "endclass\n"
      "module m; endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "expression using 'super' to access base class "
                            "value parameter 'P' is not a constant expression",
                            4, "8.15"));
}

TEST(SuperElaboration, SuperNewOutsideAConstructorIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class A;\n"
      "  function new(int k = 0); endfunction\n"
      "endclass\n"
      "class B extends A;\n"
      "  int y = super.new();\n"
      "  function new(int a = 1);\n"
      "    typedef int t_t;\n"
      "    super.new(a);\n"
      "    y = a;\n"
      "  endfunction\n"
      "  function int f(int b = super.new());\n"
      "    return b;\n"
      "  endfunction\n"
      "  function void g();\n"
      "    super.new();\n"
      "  endfunction\n"
      "  function int h();\n"
      "    y = 1 + super.new();\n"
      "    if (y > 0) super.new;\n"
      "    return y;\n"
      "  endfunction\n"
      "endclass\n"
      "module m; B b; endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  for (const int kLine : {5, 11, 15, 18, 19}) {
    EXPECT_TRUE(ReportedError(diags,
                              "super.new() is written outside a constructor, "
                              "whose first statement is the only place for it",
                              kLine, "8.15"))
        << kLine;
  }
  for (const int kLine : {7, 8, 9, 12, 20}) {
    EXPECT_FALSE(ErrorOnLine(diags, kLine)) << kLine;
  }
}

TEST(SuperElaboration, SuperAnywhereInAClassWithoutABaseIsReported) {
  const std::string kMethods =
      "  function void f1(); int k = super.y; endfunction\n"
      "  function void f2(); begin int k = super.g(); end endfunction\n"
      "  function void f3(); y = {super.y}; endfunction\n"
      "  function void f4(); $display(super.y); endfunction\n"
      "  function void f5(); if (super.y) y = 1; endfunction\n"
      "  function void f6(); for (int i = super.y; i < 1; i++) y = 1; "
      "endfunction\n"
      "  function void f7(); case (y) super.y: y = 1; endcase endfunction\n"
      "  task t1(); #(super.y) y = 1; endtask\n"
      "  task t2(); @(super.y) y = 1; endtask\n"
      "endclass\n"
      "module m; endmodule\n";
  ElabFixture f;
  ElaborateSrc("class A; int y;\n" + kMethods, f);
  for (int line = 2; line <= 10; ++line) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "'super' shall only be used in a derived class",
                              line, "8.15"))
        << line;
  }
  EXPECT_TRUE(
      ElabOk("class B; int y; function int g(); return y; endfunction "
             "endclass class A extends B;\n" +
             kMethods));
}

}  // namespace
