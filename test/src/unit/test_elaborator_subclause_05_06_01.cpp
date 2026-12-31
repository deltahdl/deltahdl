#include <gtest/gtest.h>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

namespace {

TEST(EscapedIdentifierElaboration, EscapedIdentifierElaborates) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  logic \\bus+a ;\n"
             "  assign \\bus+a = 1'b0;\n"
             "endmodule\n"));
}

TEST(EscapedIdentifierElaboration, EscapedKeywordAsIdentifierElaborates) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  logic \\module ;\n"
             "  assign \\module = 1'b0;\n"
             "endmodule\n"));
}

TEST(EscapedIdentifierElaboration, MultipleEscapedIdentifiersElaborate) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  logic \\a+b , \\c-d ;\n"
             "  assign \\a+b = 1'b0;\n"
             "  assign \\c-d = 1'b1;\n"
             "endmodule\n"));
}

TEST(EscapedIdentifierElaboration, EscapedIdentifierInExpressionElaborates) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  logic [7:0] \\x! , result;\n"
             "  assign result = \\x! + 8'd1;\n"
             "endmodule\n"));
}

TEST(EscapedIdentifierElaboration, EscapedIdentMatchesSimpleIdent) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  logic [7:0] cpu3;\n"
             "  assign \\cpu3 = 8'd42;\n"
             "endmodule\n"));
}

TEST(EscapedIdentifierElaboration, EscapedDeclResolvesSimpleRef) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  logic [7:0] \\cpu3 ;\n"
             "  assign cpu3 = 8'd5;\n"
             "endmodule\n"));
}

struct NamedDesign {
  const char* what;
  const char* src;
};

const NamedDesign kNamedByNoCharacter[] = {
    {"an enumeration constant of a package read by wildcard",
     "package p;\n"
     "  typedef enum {\\ , B} e_t;\n"
     "  int v;\n"
     "endpackage\n"
     "module m;\n"
     "  import p::*;\n"
     "  int y;\n"
     "  initial y = v + B;\n"
     "endmodule\n"},
    {"the formal of a production",
     "module m;\n"
     "  int x;\n"
     "  initial randsequence (main)\n"
     "    main : p(1);\n"
     "    p (int \\ ) : { x = 1; };\n"
     "  endsequence\n"
     "endmodule\n"},
    {"a task",
     "module m;\n"
     "  int y;\n"
     "  task \\ (); y = 1; endtask\n"
     "  initial \\ ();\n"
     "endmodule\n"},
    {"a genvar and a variable of a block",
     "module m;\n"
     "  genvar \\ ;\n"
     "  int y;\n"
     "  for (\\ = 0; \\ < 2; \\ = \\ + 1) begin : g\n"
     "    int v;\n"
     "  end\n"
     "  initial begin\n"
     "    int \\ ;\n"
     "    \\ = 1;\n"
     "    y = \\ ;\n"
     "  end\n"
     "endmodule\n"},
    {"a type of the compilation unit",
     "typedef byte \\ ;\n"
     "function int width();\n"
     "  return $bits(\\ );\n"
     "endfunction\n"
     "module m;\n"
     "  int w;\n"
     "  initial w = width();\n"
     "endmodule\n"},
};

TEST(EscapedIdentifierElaboration, ADeclarationMayBeNamedByNoCharacter) {
  for (const NamedDesign& design : kNamedByNoCharacter)
    EXPECT_TRUE(ElabOk(design.src)) << design.what;
}

const NamedDesign kNamedByOtherCharacters[] = {
    {"digits, for the module a path starts at",
     "module \\12 ;\n"
     "  int a;\n"
     "  int y;\n"
     "  initial y = \\12 .a;\n"
     "endmodule\n"},
    {"a dollar sign and a plus, for a structure",
     "module m;\n"
     "  struct { int a; } \\$+ ;\n"
     "  int y;\n"
     "  initial y = \\$+ .a;\n"
     "endmodule\n"},
    {"a keyword, for a package",
     "package \\local ;\n"
     "  int y = 3;\n"
     "endpackage\n"
     "module m;\n"
     "  int x;\n"
     "  initial x = \\local ::y;\n"
     "endmodule\n"},
};

TEST(EscapedIdentifierElaboration, DigitsSignsAndKeywordsMakeNames) {
  for (const NamedDesign& design : kNamedByOtherCharacters)
    EXPECT_TRUE(ElabOk(design.src)) << design.what;
}

TEST(EscapedIdentifierElaboration, ANameOfDigitsNothingDeclaresIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int y;\n"
      "  initial y = \\12 .a;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "hierarchical name '12' resolves to no declaration",
                            3, "23.8"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
