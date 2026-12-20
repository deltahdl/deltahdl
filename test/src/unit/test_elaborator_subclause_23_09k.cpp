#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_param_value.h"
#include "helpers_reported_error.h"
#include "helpers_rtlir_lookup.h"

using namespace delta;

namespace {

struct BlockForm {
  const char* open;
  const char* close;
};

constexpr BlockForm kBlockForms[] = {
    {"if (1) begin : g\n", "end\n"},
    {"case (1) 1: begin : g\n", "end endcase\n"},
    {"for (genvar k = 0; k < 1; k++) begin : g\n", "end\n"},
};

struct NamedTwice {
  const char* of_module;
  const char* of_block;
  const char* call;
  int64_t modules;
  int64_t blocks;
};

constexpr NamedTwice kNamedTwice[] = {
    {"bit [6:0] v;\n", "bit [2:0] v;\n", "$bits(v)", 7, 3},
    {"wire [6:0] v;\n", "wire [2:0] v;\n", "$bits(v)", 7, 3},
    {"bit [6:0] v;\n", "wire [2:0] v;\n", "$bits(v)", 7, 3},
    {"bit [1:0] v [9];\n", "bit [2:0] v [4];\n", "$bits(v)", 18, 12},
    {"bit v [9];\n", "bit v [4];\n", "$size(v)", 9, 4},
    {"bit v [1:8];\n", "bit v [5:2];\n", "$left(v)", 1, 5},
    {"bit v [9];\n", "bit v [4][2];\n", "$unpacked_dimensions(v)", 1, 2},
    {"localparam bit [6:0] v = 1;\n", "bit [2:0] v;\n", "$bits(v)", 7, 3},
    {"bit [6:0] v;\n", "localparam bit [2:0] v = 1;\n", "$bits(v)", 7, 3},
    {"localparam bit v [9] = '{default: 0};\n", "bit v [4];\n", "$size(v)", 9,
     4},
    {"bit v [9];\n", "localparam bit v [4] = '{default: 0};\n", "$size(v)", 9,
     4},
    {"localparam int W = 9;\nlocalparam bit v [W] = '{default: 0};\n",
     "localparam int W = 4;\nlocalparam bit v [W] = '{default: 0};\n",
     "$size(v)", 9, 4},
    {"localparam int W = 9;\nlocalparam v = {W{1'b1}};\n",
     "localparam int W = 4;\nlocalparam v = {W{1'b1}};\n", "$bits(v)", 9, 4},
    {"typedef enum {A, B} outer_t;\nouter_t v;\n",
     "typedef enum {C = 5, D, E = 9} inner_t;\ninner_t v;\n", "v.num()", 2, 3},
    {"typedef enum {A, B} outer_t;\nouter_t v;\n",
     "typedef enum {C = 5, D, E = 9} inner_t;\ninner_t v;\n", "v.first()", 0,
     5},
    {"typedef enum {A, B} outer_t;\nouter_t v;\n",
     "typedef enum {C = 5, D, E = 9} inner_t;\ninner_t v;\n", "v.last()", 1, 9},
};

std::string Constant(const std::string& call) {
  return "localparam int N = " + call + ";\n";
}

std::string Nested(const std::string& items) {
  return "if (1) begin : h\n" + items + "end\n";
}

std::string InModule(const std::string& items, const BlockForm& form,
                     const std::string& block, const std::string& after = "") {
  return "module m;\n" + items + form.open + block + form.close + after +
         "endmodule\n";
}

void ExpectConstant(const std::string& src, int64_t value) {
  SCOPED_TRACE(src);
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(src, f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  EXPECT_EQ(ParamValue(design, "N"), value);
}

TEST(NearestDeclaration, AQueryTakesTheBlocksOwnDeclaration) {
  for (const BlockForm& form : kBlockForms) {
    for (const NamedTwice& named : kNamedTwice) {
      const std::string kBlock = named.of_block + Constant(named.call);
      ExpectConstant(InModule("", form, kBlock), named.blocks);
      ExpectConstant(InModule(named.of_module, form, kBlock), named.blocks);
    }
  }
}

TEST(NearestDeclaration, AQueryTakesTheModulesWhereNoBlockDeclaresTheName) {
  for (const BlockForm& form : kBlockForms) {
    for (const NamedTwice& named : kNamedTwice) {
      const std::string kRead = Constant(named.call);
      ExpectConstant(InModule(named.of_module, form, kRead), named.modules);
      ExpectConstant(InModule(named.of_module, form, Nested(kRead)),
                     named.modules);
    }
  }
}

TEST(NearestDeclaration, AQueryInANestedBlockTakesTheOuterBlocks) {
  for (const BlockForm& form : kBlockForms) {
    for (const NamedTwice& named : kNamedTwice) {
      const std::string kBlock = named.of_block + Nested(Constant(named.call));
      ExpectConstant(InModule("", form, kBlock), named.blocks);
      ExpectConstant(InModule(named.of_module, form, kBlock), named.blocks);
    }
  }
}

TEST(NearestDeclaration, AQueryAfterTheBlockTakesTheModules) {
  for (const BlockForm& form : kBlockForms) {
    for (const NamedTwice& named : kNamedTwice) {
      ExpectConstant(
          InModule(named.of_module, form, named.of_block, Constant(named.call)),
          named.modules);
    }
  }
}

TEST(NearestDeclaration, ATypeReferenceTakesTheBlocksOwnDeclaration) {
  for (const BlockForm& form : kBlockForms) {
    for (const NamedTwice& named : kNamedTwice) {
      if (std::string_view(named.call) != "$bits(v)") continue;
      const std::string kRead = "var type(v) x;\n" + Constant("$bits(x)");
      ExpectConstant(InModule(named.of_module, form, named.of_block + kRead),
                     named.blocks);
      ExpectConstant(
          InModule(named.of_module, form, named.of_block + Nested(kRead)),
          named.blocks);
      ExpectConstant(InModule(named.of_module, form, kRead), named.modules);
    }
  }
}

struct SizedConstant {
  const char* declaration;
  const char* call;
};

constexpr SizedConstant kSizedConstants[] = {
    {"localparam bit v [W] = '{default: 0};\n", "$size(v)"},
    {"localparam bit [W-1:0] v = 0;\n", "$bits(v)"},
    {"localparam v = {W{1'b1}};\n", "$bits(v)"},
};

TEST(NearestDeclaration, AConstantsRangeIsReadWhereTheConstantIsDeclared) {
  for (const BlockForm& form : kBlockForms) {
    for (const SizedConstant& sized : kSizedConstants) {
      const std::string kRead =
          "localparam int W = 2;\n" + Constant(sized.call);
      const std::string kDeclared =
          std::string("localparam int W = 5;\n") + sized.declaration;
      ExpectConstant(InModule(kDeclared, form, kRead), 5);
      ExpectConstant(
          InModule("localparam int W = 9;\n", form, kDeclared + Nested(kRead)),
          5);
    }
  }
}

TEST(NearestDeclaration, TheSizeOfAQueueIsReportedAsNoConstant) {
  constexpr std::string_view kReport =
      "localparam 'N' initializer is not a constant expression";
  for (const BlockForm& form : kBlockForms) {
    for (const char* ahead : {"\n", "bit v [4];\n"}) {
      const std::string kSrc =
          InModule(ahead, form, "int v [$];\n" + Constant("$size(v)"));
      SCOPED_TRACE(kSrc);
      ElabFixture f;
      ElaborateSrc(kSrc, f, "m");
      EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kReport, 5, "6.20.4"));
      EXPECT_EQ(f.diag.ErrorCount(), 1u);
    }
    ExpectConstant(
        InModule("int v [$];\n", form, "bit v [4];\n" + Constant("$size(v)")),
        4);
  }
}

struct TypeNamed {
  const char* of_module;
  const char* of_block;
  const char* operand;
  const char* text;
};

constexpr TypeNamed kTypesNamed[] = {
    {"bit [6:0] v;\n", "logic [2:0] v;\n", "v", "logic[2:0]"},
    {"bit [6:0] v [2];\n", "logic [2:0] v [5];\n", "v", "logic[2:0]$[0:4]"},
    {"bit [6:0] v [2];\n", "logic [2:0] v [5];\n", "v[0]", "logic[2:0]"},
    {"localparam int W = 7;\nbit [W-1:0] v;\n",
     "localparam int W = 3;\nlogic [W-1:0] v;\n", "v", "logic[2:0]"},
    {"localparam int W = 7;\nbit [W-1:0] v [2];\n",
     "localparam int W = 3;\nlogic [W-1:0] v [5];\n", "v[0]", "logic[2:0]"},
    {"localparam real v = 1.5;\n", "bit [2:0] v;\n", "v * v", "bit[2:0]"},
};

void ExpectTypeName(const std::string& src, std::string_view text) {
  SCOPED_TRACE(src);
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(src, f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  const RtlirParamDecl* name = FindParam(design, "m", "T");
  ASSERT_NE(name, nullptr);
  EXPECT_EQ(name->resolved_string, text);
}

TEST(NearestDeclaration, ATypeNameIsThatOfTheBlocksOwnDeclaration) {
  for (const BlockForm& form : kBlockForms) {
    for (const TypeNamed& named : kTypesNamed) {
      const std::string kRead =
          std::string("localparam string T = $typename(") + named.operand +
          ");\n";
      const std::string kBlock = named.of_block + kRead;
      const std::string kNested =
          named.of_block + Nested("localparam int W = 2;\n" + kRead);
      ExpectTypeName(InModule("", form, kBlock), named.text);
      ExpectTypeName(InModule(named.of_module, form, kBlock), named.text);
      ExpectTypeName(InModule(named.of_module, form, kNested), named.text);
    }
  }
}

struct ConstantNamedTwice {
  const char* of_module;
  const char* of_block;
};

constexpr ConstantNamedTwice kConstantsNamedTwice[] = {
    {"localparam int K = 1;\n", "localparam int K = 7;\n"},
    {"localparam int K = 1;\n", "enum int {K = 7} e;\n"},
    {"localparam int K = 1;\n", "typedef enum int {K = 7} e_t;\n"},
    {"enum int {K = 1} e;\n", "localparam int K = 7;\n"},
    {"typedef enum int {K = 1} e_t;\n", "enum int {K = 7} e;\n"},
    {"typedef enum int {K = 1} e_t;\n", "typedef enum int {K = 7} e_t;\n"},
};

TEST(NearestDeclaration, AConstantExpressionTakesTheBlocksOwnConstant) {
  for (const BlockForm& form : kBlockForms) {
    for (const ConstantNamedTwice& named : kConstantsNamedTwice) {
      const std::string kModule = named.of_module;
      const std::string kRead = Constant("K + 1");
      const std::string kInner = Nested(named.of_block + kRead);
      ExpectConstant(InModule(kModule, form, named.of_block + kRead), 8);
      ExpectConstant(InModule(kModule, form, named.of_block + Nested(kRead)),
                     8);
      ExpectConstant(InModule(kModule, form, Nested(named.of_block) + kRead),
                     2);
      ExpectConstant(InModule(kModule, form, kRead), 2);
      ExpectConstant(InModule("", form, kModule + kInner), 8);
    }
  }
}

TEST(NearestDeclaration, TwoConstantsOfOneNameInABlockAreReported) {
  for (const BlockForm& form : kBlockForms) {
    ElabFixture f;
    ElaborateSrc(InModule("enum int {K = 1} e;\n", form,
                          "enum int {K = 7} a;\nenum int {K = 8} b;\n"),
                 f, "m");
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "enum member name 'K' is already declared in this scope", 5, "6.19"));
    EXPECT_FALSE(ReportedError(
        f.diag.Diagnostics(),
        "enum member name 'K' is already declared in this scope", 4, "6.19"));
  }
}

TEST(NearestDeclaration, ANestedBlocksTypeLeavesTheOuterBlocksConstants) {
  for (const BlockForm& form : kBlockForms) {
    const std::string kNested = Nested("typedef enum int {B = 4} e_t;\n");
    ExpectConstant(
        InModule("", form,
                 "typedef enum int {A = 3} e_t;\n" + kNested + Constant("A")),
        3);
  }
}

TEST(NearestDeclaration, AContinuousAssignmentDrivesTheBlocksOwnNet) {
  for (const BlockForm& form : kBlockForms) {
    ElabFixture f;
    ElaborateSrc(InModule("localparam int W = 1;\n", form,
                          "wire W;\nassign W = 1'b1;\n"),
                 f, "m");
    EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  }
}

TEST(NearestDeclaration, AContinuousAssignmentToTheBlocksConstantIsReported) {
  for (const BlockForm& form : kBlockForms) {
    ElabFixture f;
    ElaborateSrc(InModule("wire W;\n", form,
                          "localparam int W = 1;\nassign W = 1'b1;\n"),
                 f, "m");
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "continuous assignment to parameter 'W'", 5,
                              "10.3"));
  }
}

}  // namespace
