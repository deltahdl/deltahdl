#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <initializer_list>
#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_param_value.h"
#include "helpers_reported_error.h"
#include "helpers_rtlir_lookup.h"

using namespace delta;

namespace {

constexpr std::string_view kDeclarations =
    "package pk;\n"
    "  int pv;\n"
    "  localparam int pp = 3;\n"
    "endpackage\n"
    "class K;\n"
    "  static int n = 1;\n"
    "  localparam int q = 5;\n"
    "endclass\n"
    "class Y #(type U = int, int W = 1);\n"
    "endclass\n"
    "module m #(int P = 0);\n"
    "endmodule\n"
    "interface interface_i #(int P = 0);\n"
    "endinterface\n"
    "program p #(int P = 0);\n"
    "endprogram\n"
    "module mt #(type U = int);\n"
    "endmodule\n"
    "function automatic int cf();\n"
    "  return 4;\n"
    "endfunction\n"
    "typedef enum {E0, E1} e_t;\n";

constexpr std::string_view kHostItems =
    "  int v;\n"
    "  wire w;\n"
    "  localparam int lp = 2;\n"
    "  function int nf();\n"
    "    return v;\n"
    "  endfunction\n";

struct Host {
  std::string_view name;
  std::string_view head;
  std::string_view open;
  std::string_view close;
  std::string_view tail;
  std::initializer_list<std::string_view> targets;
};

constexpr std::initializer_list<Host> kHosts = {
    {"module",
     "module top #(type T = K);\n",
     "",
     "",
     "endmodule\n",
     {"m", "interface_i", "p"}},
    {"generate block",
     "module top #(type T = K);\n",
     "  if (1) begin : g\n",
     "  end\n",
     "endmodule\n",
     {"m", "interface_i", "p"}},
    {"interface",
     "interface host #(type T = K);\n",
     "",
     "",
     "endinterface\nmodule top;\n  host h();\nendmodule\n",
     {"interface_i"}},
};

std::string HostDesign(const Host& host, std::string_view instance) {
  return std::format("{}{}{}{}    {}\n{}{}", kDeclarations, host.head,
                     kHostItems, host.open, instance, host.close, host.tail);
}

std::string NamedInstance(std::string_view target, std::string_view value) {
  return std::format("{} #(.P({})) probe();", target, value);
}

std::string OrderedInstance(std::string_view target, std::string_view value) {
  return std::format("{} #({}) probe();", target, value);
}

void ExpectClean(const std::string& src) {
  ElabFixture f;
  ElaborateSrc(src, f);
  for (const Diagnostic& diag : f.diag.Diagnostics()) {
    if (diag.severity == DiagSeverity::kError)
      ADD_FAILURE() << "line " << diag.loc.line << ": " << diag.message;
  }
}

void ExpectReportedAtTheInstance(const std::string& src,
                                 std::string_view message) {
  ElabFixture f;
  ElaborateSrc(src, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message,
                            LineHolding(src, "probe("), "6.20.2"));
}

template <typename Check>
void ForEachWrittenForm(std::string_view target,
                        std::initializer_list<std::string_view> values,
                        const Check& check) {
  for (std::string_view value : values) {
    for (const std::string& instance :
         {NamedInstance(target, value), OrderedInstance(target, value)}) {
      check(instance);
    }
  }
}

template <typename Check>
void ForEachHostedInstance(std::initializer_list<std::string_view> values,
                           const Check& check) {
  for (const Host& host : kHosts) {
    for (std::string_view target : host.targets) {
      ForEachWrittenForm(target, values, [&](const std::string& instance) {
        SCOPED_TRACE(std::format("{}: {}", host.name, instance));
        check(target, HostDesign(host, instance));
      });
    }
  }
}

TEST(InstanceOverrideOperands, ForbiddenOperandInAnInstanceOverrideIsReported) {
  ForEachHostedInstance(
      {"v", "w", "top.lp", "K::n", "T::n", "pk::pv", "nf()", "Y#(byte, v)::W"},
      [](std::string_view target, const std::string& src) {
        ExpectReportedAtTheInstance(
            src, std::format("override of parameter 'P' of '{}' is not a "
                             "constant expression",
                             target));
      });
}

TEST(InstanceOverrideOperands, AllowedOperandInAnInstanceOverrideIsAccepted) {
  ForEachHostedInstance(
      {"lp", "pk::pp", "E1", "cf()", "cf() + 1", "$bits(v)", "K::q", "T::q",
       "Y#(byte, 2)::W", "Y#(.U(byte), .W(2))::W"},
      [](std::string_view, const std::string& src) { ExpectClean(src); });
}

TEST(InstanceOverrideOperands, GenvarInAnInstanceOverrideIsAccepted) {
  for (std::string_view target : {"m", "interface_i", "p"}) {
    for (const std::string& instance :
         {NamedInstance(target, "g"), OrderedInstance(target, "g")}) {
      SCOPED_TRACE(instance);
      ExpectClean(
          std::format("{}module top;\n"
                      "  for (genvar g = 0; g < 2; g++) begin : b\n"
                      "    {}\n"
                      "  end\n"
                      "endmodule\n",
                      kDeclarations, instance));
    }
  }
}

constexpr std::initializer_list<std::string_view> kDataTypes = {
    "int",
    "logic [7:0]",
    "e_t",
    "K",
    "T",
    "enum {A}",
    "struct packed { bit a; }"};

TEST(InstanceOverrideOperands,
     DataTypeGivenToAValueParameterInAnInstanceOverrideIsReported) {
  ForEachHostedInstance(
      kDataTypes, [](std::string_view target, const std::string& src) {
        ExpectReportedAtTheInstance(
            src, std::format("override of value parameter 'P' of '{}' is a "
                             "data type, not an expression",
                             target));
      });
}

TEST(InstanceOverrideOperands,
     DataTypeGivenToATypeParameterInAnInstanceOverrideIsAccepted) {
  for (std::string_view type : kDataTypes) {
    for (const std::string& instance :
         {std::format("mt #(.U({})) probe();", type),
          std::format("mt #({}) probe();", type)}) {
      SCOPED_TRACE(instance);
      ExpectClean(HostDesign(*kHosts.begin(), instance));
    }
  }
}

struct SizedBound {
  std::string_view written;
  uint32_t width;
};

TEST(RealValueOfAnIntegralConstant,
     APackagesOrTheUnitsConstantIsRoundedAndHeldInItsType) {
  constexpr std::string_view kConstants =
      "package pk;\n"
      "  typedef real r_t;\n"
      "  typedef byte b_t;\n"
      "  typedef logic [3:0] n_t;\n"
      "  localparam int KI = 5.7;\n"
      "  localparam int KN = -5.7;\n"
      "  localparam byte KB = 257.6;\n"
      "  localparam [3:0] KW = 17.6;\n"
      "  localparam signed KS = 5.7;\n"
      "  localparam b_t KT = 5.7;\n"
      "  localparam n_t K4 = 21.5;\n"
      "  localparam r_t KQ = 5.7;\n"
      "  localparam int K2 = KQ * 2;\n"
      "endpackage\n"
      "localparam int UI = 5.7;\n"
      "localparam shortint UH = 2.5;\n"
      "localparam signed US = -2.5;\n";
  for (const SizedBound& bound : std::initializer_list<SizedBound>{
           {.written = "pk::KI", .width = 7},
           {.written = "pk::KN", .width = 7},
           {.written = "pk::KB", .width = 3},
           {.written = "pk::KW", .width = 3},
           {.written = "pk::KS", .width = 7},
           {.written = "KT", .width = 7},
           {.written = "K4", .width = 7},
           {.written = "K2", .width = 12},
           {.written = "UI", .width = 7},
           {.written = "UH", .width = 4},
           {.written = "$unit::US", .width = 4}}) {
    SCOPED_TRACE(bound.written);
    ElabFixture f;
    auto* design = ElaborateSrc(std::format("{}module m;\n"
                                            "  import pk::*;\n"
                                            "  logic [{}:0] a;\n"
                                            "endmodule\n",
                                            kConstants, bound.written),
                                f, "m");
    ASSERT_NE(design, nullptr);
    EXPECT_FALSE(f.has_errors);
    EXPECT_EQ(design->top_modules[0]->variables.back().width, bound.width);
  }
}

TEST(SignedConstantWithNoRange, ItIsSignedAtTheWidthOfItsValueInEveryScope) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "localparam signed UV = 4'hf;\n"
      "localparam UU = 4'hf;\n"
      "package p;\n"
      "  localparam signed V = 4'hf;\n"
      "endpackage\n"
      "class C;\n"
      "  localparam signed V = 4'hf;\n"
      "endclass\n"
      "class D #(signed V = 4'hf);\n"
      "endclass\n"
      "module c #(parameter signed P = 0);\n"
      "  localparam int E = P * 3;\n"
      "endmodule\n"
      "module m;\n"
      "  localparam signed MV = 4'hf;\n"
      "  localparam signed MS = 8'h7f;\n"
      "  localparam signed MW = 'hff;\n"
      "  c #(.P(4'hf)) u();\n"
      "  localparam int E1 = UV * 3, E2 = p::V * 3, E3 = C::V * 3,\n"
      "                  E4 = D#()::V * 3, E5 = MV * 3, E6 = MS * 3,\n"
      "                  E7 = MW * 3, E8 = UU * 3;\n"
      "  localparam int L1 = UV < 0, L2 = p::V < 0, L3 = C::V < 0,\n"
      "                  L4 = D#()::V < 0, L5 = MV < 0, L6 = UU < 0;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  for (std::string_view name : {"E1", "E2", "E3", "E4", "E5"}) {
    EXPECT_EQ(ParamValue(design, name), -3) << name;
  }
  EXPECT_EQ(ParamValue(design, "E6"), 381);
  EXPECT_EQ(ParamValue(design, "E7"), 765);
  EXPECT_EQ(ParamValue(design, "E8"), 45);
  for (std::string_view name : {"L1", "L2", "L3", "L4", "L5"}) {
    EXPECT_EQ(ParamValue(design, name), 1) << name;
  }
  EXPECT_EQ(ParamValue(design, "L6"), 0);
  const RtlirParamDecl* overridden = FindParam(design, "c", "E");
  ASSERT_NE(overridden, nullptr);
  EXPECT_TRUE(overridden->is_resolved);
  EXPECT_EQ(overridden->resolved_value, -3);
}

TEST(SignedConstantWithNoRange, AValueThatHoldsANetIsNoConstant) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(type T = int); localparam int W = 1; endclass\n"
      "module m #(parameter type TP = int);\n"
      "  wire [7:0] n, k;\n"
      "  localparam P = C#(type(P))::W + n + TP;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'P' initializer is not a constant expression", 4, "6.20.4"));
}

TEST(ParameterValueOperands, AHierarchicalNameInAMethodOrListIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module sub; string s; int n; endmodule\n"
      "module m;\n"
      "  sub u();\n"
      "  parameter string S = \"ab\";\n"
      "  parameter int P1 = u.s.len();\n"
      "  parameter int P2 = S.getc(u.n);\n"
      "  parameter int P3 = {u.n, 1'b0};\n"
      "endmodule\n",
      f, "m");
  uint32_t line = 5;
  for (const char* name : {"P1", "P2", "P3"}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        std::format("parameter '{}' value contains a hierarchical reference",
                    name),
        line, "6.20.2"))
        << name;
    ++line;
  }
  EXPECT_TRUE(f.has_errors);
}

}  // namespace
