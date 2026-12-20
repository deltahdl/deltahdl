#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_first_child_param_value.h"
#include "helpers_param_value.h"
#include "helpers_reported_error.h"
#include "helpers_rtlir_lookup.h"

using namespace delta;

namespace {

struct BlockForm {
  const char* open;
  const char* close;
};

constexpr BlockForm kNestedForms[] = {
    {"if (1) begin : b\n", "end\n"},
    {"case (1) 1: begin : b\n", "end endcase\n"},
    {"for (genvar j = 0; j < 1; j++) begin : b\n", "end\n"},
};

constexpr const char* kReadsTheName =
    "logic [i:0] v;\n"
    "localparam int B = $bits(v);\n"
    "localparam int Q = i * 2;\n"
    "child #(.P(i)) u ();\n"
    "if (i == 7) begin : c\n"
    "  localparam int R = 1;\n"
    "end\n";

std::string InLoop(const std::string& items) {
  return "module child #(parameter int P = 0) ();\nendmodule\n"
         "module m;\n"
         "for (genvar i = 1; i < 2; i++) begin : l\n" +
         items + "end\nendmodule\n";
}

void ExpectEachReadTakes(const std::string& src, int64_t value) {
  SCOPED_TRACE(src);
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(src, f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  EXPECT_EQ(ParamValue(design, "B"), value + 1);
  EXPECT_EQ(ParamValue(design, "Q"), value * 2);
  EXPECT_EQ(ParamValue(FirstChild(FindModule(design, "m")), "P"), value);
  EXPECT_EQ(ParamValue(design, "R"), value == 7 ? 1 : -1);
}

TEST(LoopIndexConstant, ANestedBlocksOwnConstantHidesIt) {
  for (const char* declaration :
       {"localparam int i = 7;\n", "enum int {i = 7} e;\n",
        "typedef enum int {i = 7} e_t;\n"}) {
    const std::string kRead = std::string(declaration) + kReadsTheName;
    for (const BlockForm& form : kNestedForms) {
      ExpectEachReadTakes(InLoop(form.open + kRead + form.close), 7);
      ExpectEachReadTakes(InLoop("if (1) begin : a\n" + (form.open + kRead) +
                                 form.close + "end\n"),
                          7);
      ExpectEachReadTakes(
          InLoop("if (1) begin : a\n" + std::string(declaration) + form.open +
                 kReadsTheName + form.close + "end\n"),
          7);
    }
  }
}

TEST(LoopIndexConstant, ANestedBlockWithNoSuchNameReadsIt) {
  ExpectEachReadTakes(InLoop(kReadsTheName), 1);
  for (const BlockForm& form : kNestedForms) {
    const std::string kNested =
        std::string(form.open) + kReadsTheName + form.close;
    ExpectEachReadTakes(InLoop(kNested), 1);
    ExpectEachReadTakes(InLoop("if (1) begin : a\n" + kNested + "end\n"), 1);
    ExpectEachReadTakes(
        InLoop("if (1) begin : a\nlocalparam int i = 7;\nend\n" + kNested), 1);
  }
}

constexpr const char* kLikeNamed[] = {
    "\n",
    "localparam bit [6:0] i = 5;\n",
    "bit [6:0] i;\n",
    "wire [6:0] i;\n",
    "bit i [9];\n",
    "enum bit [6:0] {i = 5} e;\n",
};

struct LoopPlace {
  const char* open;
  const char* close;
};

constexpr LoopPlace kLoopPlaces[] = {
    {"for (genvar i = 2; i < 3; i++) begin : l\n", "end\n"},
    {"for (genvar i = 2; i < 3; i++) begin : l\nif (1) begin : n\n",
     "end\nend\n"},
};

std::string LoopReading(const char* unit, const LoopPlace& place,
                        const char* outer, const std::string& items) {
  return std::string(unit) + " m;\n" + outer + "if (1) begin : o\n" +
         place.open + items + place.close + "end\nend" + unit + "\n";
}

void ExpectConstant(const std::string& src, std::string_view name,
                    int64_t value) {
  SCOPED_TRACE(src);
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(src, f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  EXPECT_EQ(ParamValue(design, name), value);
}

struct IndexRead {
  const char* items;
  int64_t value;
};

constexpr IndexRead kIndexReads[] = {
    {"localparam int N = i;\n", 2},
    {"localparam int N = $bits(i);\n", 32},
    {"localparam int N = $size(i);\n", 32},
    {"localparam int N = $left(i);\n", 31},
    {"localparam int N = $unpacked_dimensions(i);\n", 0},
    {"bit [2:0] w;\nlocalparam int N = $bits(w);\n", 3},
};

TEST(LoopIndexConstant, ItIsAnIntegerWhateverAnOuterScopeDeclares) {
  for (const LoopPlace& place : kLoopPlaces) {
    for (const char* outer : kLikeNamed) {
      for (const IndexRead& read : kIndexReads) {
        ExpectConstant(LoopReading("module", place, outer, read.items), "N",
                       read.value);
      }
    }
  }
}

constexpr IndexRead kIndexTypes[] = {
    {"var type(i) v;\nlocalparam int N = $bits(v);\n", 32},
    {"var type(i + 64'd1) v;\nlocalparam int N = $bits(v);\n", 64},
    {"typedef type(i) t;\nt v;\nlocalparam int N = $bits(v);\n", 32},
    {"localparam type T = type(i);\nT v;\nlocalparam int N = $bits(v);\n", 32},
    {"wire type(i) w;\nlocalparam int N = $bits(w);\n", 32},
    {"if (type(i) == type(integer)) begin : q\nlocalparam int N = 1;\nend\n",
     1},
    {"if (type(i) == type(int)) begin : q\nlocalparam int N = 1;\nend\n", -1},
};

TEST(LoopIndexConstant, ATypeReferenceToItIsInteger) {
  for (const char* unit : {"module", "interface"}) {
    for (const LoopPlace& place : kLoopPlaces) {
      for (const char* outer : kLikeNamed) {
        for (const IndexRead& read : kIndexTypes) {
          ExpectConstant(LoopReading(unit, place, outer, read.items), "N",
                         read.value);
        }
      }
    }
  }
}

}  // namespace
