#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_param_value.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

struct BlockForm {
  const char* open;
  const char* close;
};

const BlockForm kBlockForms[] = {
    {"if (1) begin : g\n", "end\n"},
    {"case (1)\n1: begin : g\n", "end\nendcase\n"},
    {"for (genvar k = 0; k < 1; k++) begin : g\n", "end\n"},
};

struct HidingValue {
  const char* declaration;
  const char* query;
  int64_t of_value;
  int64_t of_type;
};

const HidingValue kHidingValues[] = {
    {"bit [2:0] T;\n", "$bits(T)", 3, 7},
    {"wire [2:0] T;\n", "$bits(T)", 3, 7},
    {"localparam bit [2:0] T = 1;\n", "$bits(T)", 3, 7},
    {"localparam bit [2:0] T = 1;\n", "$size(T)", 3, 7},
    {"bit T [4];\n", "$size(T)", 4, 7},
};

const char* const kOuterType = "typedef bit [6:0] T;\n";

std::string Constant(const std::string& name, const std::string& query) {
  return "localparam int " + name + " = " + query + ";\n";
}

std::string InBlock(const BlockForm& form, const std::string& items) {
  return form.open + items + form.close;
}

std::string Nested(const std::string& items) {
  return "if (1) begin : h\n" + items + "end\n";
}

void ExpectConstant(const std::string& src, int64_t value) {
  SCOPED_TRACE(src);
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(src, f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  EXPECT_EQ(ParamValue(design, "N"), value);
}

TEST(NameHidesAType, AQueryInABlockTakesTheBlocksValue) {
  for (const BlockForm& form : kBlockForms) {
    for (const HidingValue& hiding : kHidingValues) {
      const std::string kRead = Constant("N", hiding.query);
      ExpectConstant(std::string("module m;\n") + kOuterType +
                         InBlock(form, hiding.declaration + kRead) +
                         "endmodule\n",
                     hiding.of_value);
      ExpectConstant(std::string("module m;\n") + kOuterType +
                         InBlock(form, hiding.declaration + Nested(kRead)) +
                         "endmodule\n",
                     hiding.of_value);
    }
  }
}

TEST(NameHidesAType, AQueryOutsideTheBlockTakesTheType) {
  for (const BlockForm& form : kBlockForms) {
    for (const HidingValue& hiding : kHidingValues) {
      const std::string kRead = Constant("N", hiding.query);
      ExpectConstant(std::string("module m;\n") + kOuterType +
                         InBlock(form, hiding.declaration) + kRead +
                         "endmodule\n",
                     hiding.of_type);
    }
  }
}

TEST(NameHidesAType, AQueryInAModuleTakesTheModulesValue) {
  for (const HidingValue& hiding : kHidingValues) {
    const std::string kModule = std::string(hiding.declaration) +
                                Constant("N", hiding.query) + "endmodule\n";
    ExpectConstant(std::string(kOuterType) + "module m;\n" + kModule,
                   hiding.of_value);
  }
  ExpectConstant(
      "package pk;\ntypedef bit [6:0] T;\nendpackage\n"
      "module m;\nimport pk::*;\nbit [2:0] T;\n" +
          Constant("N", "$bits(T)") + "endmodule\n",
      3);
}

TEST(NameHidesAType, ANestedBlocksTypeHidesAnOuterValue) {
  const char* const kTypes[] = {
      "typedef bit [6:0] T;\n",
      "localparam type T = bit [6:0];\n",
      "import pk::T;\n",
      "import pk::*;\n",
  };
  const char* const kQueries[] = {"$bits(T)", "$size(T)"};
  const std::string kPackage =
      "package pk;\ntypedef bit [6:0] T;\ntypedef bit U;\nendpackage\n";
  for (const BlockForm& form : kBlockForms) {
    for (const char* type : kTypes) {
      for (const char* query : kQueries) {
        ExpectConstant(kPackage + "module m;\nbit [2:0] T;\n" +
                           InBlock(form, type + Constant("N", query)) +
                           "endmodule\n",
                       7);
      }
    }
    ExpectConstant(
        kPackage + "module m;\nbit [2:0] T;\n" +
            InBlock(form, "import pk::U;\n" + Constant("N", "$bits(T)")) +
            "endmodule\n",
        3);
  }
}

TEST(NameHidesAType, ATypeReferenceTakesTheNearestOfThem) {
  const std::string kRead = "var type(T) v;\n" + Constant("N", "$bits(v)");
  for (const BlockForm& form : kBlockForms) {
    ExpectConstant(std::string("module m;\n") + kOuterType +
                       InBlock(form, "bit [2:0] T;\n" + kRead) + "endmodule\n",
                   3);
    ExpectConstant("module m;\nbit [2:0] T;\n" +
                       InBlock(form, kOuterType + kRead) + "endmodule\n",
                   7);
  }
}

TEST(NameHidesAType, ANestedBlocksClassHidesAnOuterValue) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  bit [2:0] T;\n"
      "  if (1) begin : g\n"
      "    class T;\n"
      "      static int s;\n"
      "    endclass\n"
      "    T v;\n"
      "    var type(T) w;\n"
      "    initial w = v;\n"
      "  end\n"
      "endmodule\n",
      f, "m");
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
}

}  // namespace
