#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>
#include <string>
#include <string_view>
#include <vector>

#include "elaborator/elaborator.h"
#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_param_value.h"
#include "helpers_reported_error.h"
#include "helpers_rtlir_lookup.h"
#include "helpers_separate_units.h"

using namespace delta;

namespace {

struct ParamDue {
  std::string_view name;
  int64_t value;
};

void ExpectParams(const std::string& src, std::initializer_list<ParamDue> due) {
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(src, f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  for (const ParamDue& param : due)
    EXPECT_EQ(ParamValue(design, param.name), param.value) << param.name;
}

constexpr const char* kUnitClass =
    "parameter W = 5;\n"
    "class C #(parameter B = 1, parameter A = W + B);\n"
    "  localparam L = W * 2;\n"
    "  localparam S = A + W;\n"
    "endclass\n";

TEST(ClassDefaultNameBinding, AUnitClassTakesTheUnitsConstant) {
  for (const char* hiding : {"localparam", "parameter"}) {
    SCOPED_TRACE(hiding);
    ExpectParams(std::string(kUnitClass) + "module m;\n  " + hiding +
                     " W = 100;\n"
                     "  localparam int HA = C#(2)::A;\n"
                     "  localparam int BL = C#(2)::L;\n"
                     "  localparam int BS = C#(2)::S;\n"
                     "  localparam int NA = C#(.B(3))::A;\n"
                     "  localparam int DA = C#()::A;\n"
                     "endmodule\n",
                 {{"HA", 7}, {"BL", 10}, {"BS", 12}, {"NA", 8}, {"DA", 6}});
  }
}

TEST(ClassDefaultNameBinding, AWrittenArgumentTakesTheReadersConstant) {
  ExpectParams(std::string(kUnitClass) +
                   "module m;\n"
                   "  localparam W = 100;\n"
                   "  localparam int WB = C#(W)::B;\n"
                   "  localparam int WA = C#(W)::A;\n"
                   "  localparam int WS = C#(1, W + 1)::S;\n"
                   "  class R #(parameter W = 100, parameter A = C#(W)::A);\n"
                   "  endclass\n"
                   "  localparam int RA = R#(30)::A;\n"
                   "  if (1) begin : g\n"
                   "    localparam W = 40;\n"
                   "    localparam int GA = C#(W)::A;\n"
                   "  end\n"
                   "endmodule\n",
               {{"WB", 100}, {"WA", 105}, {"WS", 106}, {"RA", 35}, {"GA", 45}});
}

TEST(ClassDefaultNameBinding, EachPlaceOfAConstantExpressionTakesIt) {
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(std::string(kUnitClass) +
                                         "module sub #(parameter int P = 0);\n"
                                         "endmodule\n"
                                         "module m;\n"
                                         "  localparam W = 100;\n"
                                         "  logic [C#(2)::A:0] v;\n"
                                         "  int a [C#(2)::L];\n"
                                         "  if (C#(2)::A == 7) begin : g\n"
                                         "    localparam int K = 1;\n"
                                         "  end else begin : h\n"
                                         "    localparam int K = 2;\n"
                                         "  end\n"
                                         "  sub #(.P(C#(2)::A)) s();\n"
                                         "endmodule\n",
                                     f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  const RtlirVariable* v = FindVar(design, "m", "v");
  const RtlirVariable* a = FindVar(design, "m", "a");
  const RtlirParamDecl* p = FindParam(design, "sub", "P");
  ASSERT_NE(v, nullptr);
  ASSERT_NE(a, nullptr);
  ASSERT_NE(p, nullptr);
  EXPECT_EQ(v->width, 8u);
  EXPECT_EQ(a->unpacked_size, 10u);
  EXPECT_EQ(ParamValue(design, "K"), 1);
  EXPECT_EQ(p->resolved_value, 7);
}

TEST(ClassDefaultNameBinding, AReaderInsideTheModuleHidesNoName) {
  ExpectParams(std::string(kUnitClass) +
                   "module m;\n"
                   "  if (1) begin : g\n"
                   "    localparam W = 100;\n"
                   "    localparam int GA = C#(2)::A;\n"
                   "    localparam int GL = C#(2)::L;\n"
                   "  end\n"
                   "  class R #(parameter W = 100, parameter A = C#(2)::A);\n"
                   "    localparam L = C#(2)::L;\n"
                   "  endclass\n"
                   "  localparam int RA = R#(3)::A;\n"
                   "  localparam int RL = R#(3)::L;\n"
                   "endmodule\n",
               {{"GA", 7}, {"GL", 10}, {"RA", 7}, {"RL", 10}});
}

TEST(ClassDefaultNameBinding, AModulesClassTakesTheModulesConstant) {
  ExpectParams(
      "parameter W = 900;\n"
      "module m;\n"
      "  localparam W = 5;\n"
      "  class C #(parameter B = 1, parameter A = W + B);\n"
      "    localparam L = W * 2;\n"
      "  endclass\n"
      "  if (1) begin : g\n"
      "    localparam W = 100;\n"
      "    localparam int GA = C#(2)::A;\n"
      "    localparam int GL = C#(2)::L;\n"
      "  end\n"
      "  class R #(parameter W = 100, parameter A = C#(2)::A);\n"
      "  endclass\n"
      "  localparam int RA = R#(3)::A;\n"
      "  localparam int MA = C#(2)::A;\n"
      "endmodule\n",
      {{"GA", 7}, {"GL", 10}, {"RA", 7}, {"MA", 7}});
}

TEST(ClassDefaultNameBinding, DISABLED_AConstantFunctionsArgumentHidesNoName) {
  ExpectParams(std::string(kUnitClass) +
                   "module m;\n"
                   "  localparam V = 6;\n"
                   "  class D #(parameter B = 1, parameter A = V + B);\n"
                   "  endclass\n"
                   "  function automatic int f(int W);\n"
                   "    return C#(2)::A + C#(2)::L;\n"
                   "  endfunction\n"
                   "  function automatic int g(int V);\n"
                   "    return D#(2)::A;\n"
                   "  endfunction\n"
                   "  localparam int FA = f(100);\n"
                   "  localparam int GA = g(100);\n"
                   "endmodule\n",
               {{"FA", 17}, {"GA", 8}});
}

TEST(ClassDefaultNameBinding, EachInstancesClassTakesThatInstancesConstant) {
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(
      "module sub #(parameter W = 5);\n"
      "  class C #(parameter B = 1, parameter A = W + B);\n"
      "  endclass\n"
      "  if (1) begin : g\n"
      "    localparam W = 900;\n"
      "    localparam int GA = C#(2)::A;\n"
      "  end\n"
      "endmodule\n"
      "module m;\n"
      "  sub #(50) u();\n"
      "  sub #(60) w();\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  const RtlirModule* top = FindModule(design, "m");
  ASSERT_NE(top, nullptr);
  ASSERT_EQ(top->children.size(), 2u);
  std::vector<int64_t> read;
  for (const RtlirModuleInst& inst : top->children) {
    ASSERT_NE(inst.resolved, nullptr);
    for (const RtlirParamDecl& param : inst.resolved->params)
      if (param.name == "GA") read.push_back(param.resolved_value);
  }
  EXPECT_EQ(read, (std::vector<int64_t>{52, 62}));
}

TEST(ClassDefaultNameBinding, ANameInADeclaredTypeIsTheClasssOwn) {
  ExpectParams(
      "parameter W = 3;\n"
      "class C #(parameter B = 1, parameter logic [W:0] A = 300);\n"
      "  localparam logic [W:0] L = 300;\n"
      "endclass\n"
      "module m;\n"
      "  localparam W = 7;\n"
      "  localparam int HA = C#(2)::A;\n"
      "  localparam int HL = C#(2)::L;\n"
      "  localparam int WA = C#(2, 300)::A;\n"
      "endmodule\n",
      {{"HA", 12}, {"HL", 12}, {"WA", 12}});
}

TEST(ClassDefaultNameBinding, ADeclaredTypesNameIsTheUnits) {
  ExpectParams(
      "typedef bit [7:0] T;\n"
      "class C #(parameter B = 1, parameter T A = 300);\n"
      "  localparam T L = 300;\n"
      "endclass\n"
      "class H #(type U = T, parameter B = 1, parameter U A = 300);\n"
      "endclass\n"
      "module m;\n"
      "  typedef bit [3:0] T;\n"
      "  localparam int HA = C#(2)::A;\n"
      "  localparam int HL = C#(2)::L;\n"
      "  localparam int WA = C#(2, 300)::A;\n"
      "  localparam int UD = H#(.B(2))::A;\n"
      "  localparam int UW = H#(T)::A;\n"
      "endmodule\n",
      {{"HA", 44}, {"HL", 44}, {"WA", 44}, {"UD", 44}, {"UW", 12}});
}

TEST(ClassDefaultNameBinding, ATypeClassOrFunctionInADefaultIsTheUnits) {
  ExpectParams(
      "package p;\n"
      "  function automatic int g(int x); return x + 7; endfunction\n"
      "endpackage\n"
      "typedef bit [7:0] T;\n"
      "class D #(parameter X = 1, parameter Y = X * 10);\n"
      "endclass\n"
      "function automatic int f(int x); return x + 1; endfunction\n"
      "class C #(parameter B = 1, parameter int S = $bits(T) + B,\n"
      "          parameter int N = D#(3)::Y + B, parameter int F = f(B),\n"
      "          parameter int G = p::g(B));\n"
      "endclass\n"
      "module m;\n"
      "  typedef bit [3:0] T;\n"
      "  class D #(parameter X = 1, parameter Y = X * 100);\n"
      "  endclass\n"
      "  function automatic int f(int x); return x + 50; endfunction\n"
      "  localparam int CS = C#(2)::S;\n"
      "  localparam int CN = C#(2)::N;\n"
      "  localparam int CF = C#(2)::F;\n"
      "  localparam int CG = C#(2)::G;\n"
      "endmodule\n",
      {{"CS", 10}, {"CN", 32}, {"CF", 3}, {"CG", 9}});
}

TEST(ClassDefaultNameBinding, ARealOrStringDefaultTakesTheUnitsConstant) {
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(
      "parameter real W = 1.5;\n"
      "parameter string S = \"ab\";\n"
      "class C #(parameter B = 1, parameter real A = W + B,\n"
      "          parameter string N = {S, \"c\"});\n"
      "endclass\n"
      "module m;\n"
      "  localparam real W = 100.5;\n"
      "  localparam string S = \"zz\";\n"
      "  localparam real RA = C#(2)::A;\n"
      "  localparam string SN = C#(2)::N;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  const RtlirParamDecl* real = FindParam(design, "m", "RA");
  const RtlirParamDecl* chars = FindParam(design, "m", "SN");
  ASSERT_NE(real, nullptr);
  ASSERT_NE(chars, nullptr);
  EXPECT_DOUBLE_EQ(real->resolved_real, 3.5);
  EXPECT_EQ(chars->resolved_string, "abc");
}

TEST(ClassDefaultNameBinding, ANestedClassTakesTheOuterClasssSurroundings) {
  ExpectParams(
      "parameter W = 5;\n"
      "class O #(parameter K = 1);\n"
      "  class I #(parameter P = 1, parameter Q = W + K + P);\n"
      "    localparam L = W * Q;\n"
      "  endclass\n"
      "endclass\n"
      "module m;\n"
      "  localparam W = 100;\n"
      "  localparam K = 1000;\n"
      "  localparam int NQ = O#(4)::I#(2)::Q;\n"
      "  localparam int NL = O#(4)::I#(2)::L;\n"
      "endmodule\n",
      {{"NQ", 11}, {"NL", 55}});
}

TEST(ClassDefaultNameBinding, EachCompilationUnitsClassTakesItsOwnConstant) {
  ElabFixture f;
  Elaborator elab(
      f.arena, f.diag,
      ParseUnitsApart({"parameter W = 5;\n"
                       "class C #(parameter B = 1, parameter A = W + B);\n"
                       "endclass\n"
                       "module m;\n"
                       "  localparam W = 100;\n"
                       "  localparam int Q = C#(2)::A;\n"
                       "  other o();\n"
                       "endmodule\n",
                       "parameter W = 9;\n"
                       "class C #(parameter B = 1, parameter A = W * B);\n"
                       "endclass\n"
                       "module other;\n"
                       "  localparam W = 100;\n"
                       "  localparam int Q = C#(2)::A;\n"
                       "endmodule\n"},
                      f.mgr, f.arena, f.diag));
  RtlirDesign* design = elab.Elaborate("m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  EXPECT_EQ(ParamValue(design, "Q"), 7);
  const RtlirParamDecl* other = FindParam(design, "other", "Q");
  ASSERT_NE(other, nullptr);
  EXPECT_EQ(other->resolved_value, 18);
}

constexpr const char* kEnumerations =
    "package p;\n"
    "  typedef enum { PA = 6, PB, VAL[3] = 20 } pe;\n"
    "endpackage\n"
    "package q;\n"
    "  import p::PA;\n"
    "  export p::PA;\n"
    "  typedef enum { NONE = 3, PB } qe;\n"
    "endpackage\n";

TEST(EnumerationConstantImport, EachConstantExpressionReadsOneImportedByName) {
  ExpectParams(std::string(kEnumerations) +
                   "module m;\n"
                   "  import p::PA;\n"
                   "  import p::VAL2;\n"
                   "  function int f(int x); return x * 10; endfunction\n"
                   "  localparam int R1 = PA + 1;\n"
                   "  logic [PA + 1:0] v;\n"
                   "  localparam int R2 = $bits(v);\n"
                   "  localparam int R3 = f(PA);\n"
                   "  if (PA == 6) begin : g\n"
                   "    localparam int R4 = VAL2;\n"
                   "  end\n"
                   "endmodule\n",
               {{"R1", 7}, {"R2", 8}, {"R3", 60}, {"R4", 22}});
}

TEST(EnumerationConstantImport, EachPlaceOfTheImportBindsIt) {
  for (const char* module :
       {"import p::PA;\nmodule m;\n  localparam int R = PA;\nendmodule\n",
        "module m import p::PA; #(parameter int R = PA) ();\nendmodule\n",
        "module m;\n  if (1) begin : g\n    import p::PA;\n"
        "    localparam int R = PA;\n  end\nendmodule\n",
        "module m;\n  if (1) begin : g\n    import p::*;\n"
        "    localparam int R = PA;\n  end\nendmodule\n",
        "module m;\n  import q::PA;\n  localparam int R = PA;\n"
        "endmodule\n"}) {
    SCOPED_TRACE(module);
    ExpectParams(std::string(kEnumerations) + module, {{"R", 6}});
  }
}

TEST(EnumerationConstantImport, OneImportedByNameHidesAWildcards) {
  for (const char* imports : {"  import p::*;\n  import q::PB;\n",
                              "  import q::PB;\n  import p::*;\n"}) {
    SCOPED_TRACE(imports);
    ExpectParams(std::string(kEnumerations) + "module m;\n" + imports +
                     "  localparam int R1 = PB;\n"
                     "  localparam int R2 = VAL0;\n"
                     "endmodule\n",
                 {{"R1", 4}, {"R2", 20}});
  }
}

TEST(EnumerationConstantImport, ATypeReferenceReadsTheModulesOwnName) {
  ExpectParams(std::string(kEnumerations) +
                   "module m;\n"
                   "  import p::*;\n"
                   "  byte PB;\n"
                   "  var type(PB) v;\n"
                   "  localparam int R = $bits(v);\n"
                   "endmodule\n",
               {{"R", 8}});
}

TEST(EnumerationConstantImport, ATypesImportLeavesItsConstantsOut) {
  ExpectParams(std::string(kEnumerations) +
                   "module m;\n"
                   "  import p::*;\n"
                   "  import q::qe;\n"
                   "  localparam int R = PB;\n"
                   "endmodule\n",
               {{"R", 7}});
}

TEST(EnumerationConstantImport, AModulesGeneratedConstantHidesTheUnits) {
  ExpectParams(
      "enum { VAL[2], LAST } u;\n"
      "module m;\n"
      "  enum { VAL[2] = 5 } e;\n"
      "  localparam int R1 = VAL1;\n"
      "  localparam int R2 = LAST;\n"
      "endmodule\n",
      {{"R1", 6}, {"R2", 2}});
}

TEST(ImportVisibility, ABlockOfAModuleThatImportsAPackageIsReachable) {
  EXPECT_TRUE(
      ElabOk("package p; int a; endpackage\n"
             "module c;\n"
             "  import p::*;\n"
             "  initial begin : blk\n"
             "    static int v;\n"
             "  end\n"
             "endmodule\n"
             "module t;\n"
             "  c u();\n"
             "  int x;\n"
             "  initial x = u.blk.v;\n"
             "endmodule\n"));
}

}  // namespace
