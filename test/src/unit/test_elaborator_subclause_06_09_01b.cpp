#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <initializer_list>
#include <string>
#include <string_view>
#include <vector>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr std::string_view kXzInRange =
    "packed dimension range shall not contain x or z";
constexpr std::string_view kNonConstantRange =
    "packed dimension range shall be a constant integer expression";

constexpr std::string_view kScopes =
    "package pk;\n"
    "  localparam real KR = 5.7;\n"
    "  localparam KU = 5.7;\n"
    "  localparam KV = KU * 2;\n"
    "  localparam KI = 5;\n"
    "  localparam [3:0] KW = 5.7;\n"
    "  localparam signed KS = 5.7;\n"
    "  int pv;\n"
    "  function real fr(int x); return 5.7; endfunction\n"
    "  function int fi(int x); return x + 1; endfunction\n"
    "endpackage\n"
    "package qk;\n"
    "  int qv;\n"
    "  localparam real QR = 2.5;\n"
    "endpackage\n"
    "localparam real UR = 5.7;\n"
    "localparam UU = 5.7;\n"
    "localparam int UI = 4;\n"
    "int uv;\n"
    "typedef real ur_t;\n"
    "typedef int ui_t;\n"
    "const int uc = 3;\n"
    "class K;\n"
    "  localparam real CR = 5.7;\n"
    "  localparam CU = 5.7;\n"
    "  localparam CI = 5;\n"
    "  static int sv;\n"
    "endclass\n"
    "class KP #(parameter CP = 5.7, parameter real CQ = 5.7,\n"
    "           parameter CN = 3);\n"
    "endclass\n"
    "class KD extends KP#(2);\n"
    "endclass\n";

std::string ModuleHolding(std::string_view bound) {
  return std::format(
      "{}module m;\n"
      "  import pk::*;\n"
      "  import qk::QR;\n"
      "  import qk::qv;\n"
      "  const int mc = 2;\n"
      "  wire [3:0] mw;\n"
      "  logic [{}] a;\n"
      "endmodule\n",
      kScopes, bound);
}

void ExpectNoConstantInteger(std::string_view bound) {
  const std::string kSrc = ModuleHolding(bound);
  SCOPED_TRACE(bound);
  ElabFixture f;
  Elaborate(kSrc, f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kNonConstantRange,
                            LineHolding(kSrc, "] a;"), "7.4.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 1U) << ErrorsOf(f.diag.Diagnostics());
}

void ExpectWidth(std::string_view bound, uint32_t width) {
  SCOPED_TRACE(bound);
  ElabFixture f;
  auto* design = Elaborate(ModuleHolding(bound), f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors) << ErrorsOf(f.diag.Diagnostics());
  EXPECT_EQ(design->top_modules[0]->variables.back().width, width);
}

TEST(PackedBoundNames, ARealConstantOfAnotherScopeIsReported) {
  for (const std::string_view kReal : {"pk::KR",
                                       "KR",
                                       "QR",
                                       "$unit::UR",
                                       "UR",
                                       "K::CR",
                                       "pk::KU",
                                       "KU",
                                       "UU",
                                       "K::CU",
                                       "KP#()::CP",
                                       "KP#()::CQ",
                                       "KP#(1.5)::CP",
                                       "KP#(.CN(2.5))::CN",
                                       "pk::KV",
                                       "pk::KR + 1",
                                       "-KR",
                                       "1 ? KR : 2.5",
                                       "pk::fr(1)",
                                       "5.7 + pk::KU",
                                       "KP#(1.5, 2.5)::CQ",
                                       "KP#(.CN(2))::CP"}) {
    ExpectNoConstantInteger(std::format("{}:0", kReal));
    ExpectNoConstantInteger(std::format("0:{}", kReal));
  }
  ExpectNoConstantInteger("pk::KR:UR");
}

TEST(PackedBoundNames, ARealSystemFunctionIsReported) {
  for (const std::string_view kReal :
       {"$ceil(5.2)", "$floor(5.7)", "$sqrt(9.0)", "$itor(5)",
        "$bitstoreal(64'd0)", "$ln(2.0) + 1", "1.5 + $ceil(1.2)"}) {
    ExpectNoConstantInteger(std::format("{}:0", kReal));
  }
}

TEST(PackedBoundNames, ACastToARealTypeAndATimeLiteralAreReported) {
  for (const std::string_view kReal :
       {"real'(3)", "shortreal'(3)", "ur_t'(3)", "1.5 + real'(1)", "3ns"}) {
    ExpectNoConstantInteger(std::format("{}:0", kReal));
  }
}

TEST(PackedBoundNames, AnIntegerConstantOfAnotherScopeGivesItsWidth) {
  struct Bound {
    std::string_view written;
    uint32_t width;
  };
  for (const Bound& bound : std::initializer_list<Bound>{
           {.written = "pk::KI:0", .width = 6},
           {.written = "KI:0", .width = 6},
           {.written = "K::CI:0", .width = 6},
           {.written = "UI:0", .width = 5},
           {.written = "$unit::UI:0", .width = 5},
           {.written = "KP#()::CN:0", .width = 4},
           {.written = "KP#(.CP(2))::CP:0", .width = 3},
           {.written = "KP#(2)::CN:0", .width = 4},
           {.written = "KP#(2, 2.5, 4)::CN:0", .width = 5},
           {.written = "ui_t'(5):0", .width = 6},
           {.written = "int'(KI):0", .width = 6},
           {.written = "$rtoi(pk::KR):0", .width = 6},
           {.written = "pk::fi(6):0", .width = 8},
           {.written = "pk::KW:0", .width = 7},
           {.written = "KS:0", .width = 7},
           {.written = "$clog2(KI):0", .width = 4},
           {.written = "$bits(mw)-1:0", .width = 4},
           {.written = "$bits(mw):0", .width = 5}}) {
    ExpectWidth(bound.written, bound.width);
  }
}

TEST(PackedBoundNames, AVariableOfAnotherScopeIsReported) {
  for (const std::string_view kVariable :
       {"uv", "$unit::uv", "pk::pv", "pv", "qv", "qk::qv", "K::sv", "mw",
        "pk::pv + 1", "pk::fi(uv)", "1 ? uv : 2"}) {
    ExpectNoConstantInteger(std::format("{}:0", kVariable));
    ExpectNoConstantInteger(std::format("0:{}", kVariable));
  }
}

TEST(PackedBoundNames, AConstVariableIsReported) {
  for (const std::string_view kConst : {"uc", "$unit::uc", "mc"}) {
    ExpectNoConstantInteger(std::format("{}:0", kConst));
  }
}

TEST(PackedBoundNames,
     AParameterReadThroughADerivedClassIsNotJudgedByItsDefault) {
  ElabFixture f;
  Elaborate(ModuleHolding("KD::CP:0"), f, "m");
  EXPECT_FALSE(f.has_errors) << ErrorsOf(f.diag.Diagnostics());
}

TEST(PackedBoundNames, AFormalOfACheckerIsJudgedByItsActual) {
  constexpr std::string_view kChecker =
      "checker c(int n, int k);\n"
      "  logic [n:0] a;\n"
      "  logic [k:0] b;\n"
      "endchecker\n";
  ElabFixture constant;
  Elaborate(std::format("{}module m;\n  c i(3, 4);\nendmodule\n", kChecker),
            constant, "m");
  EXPECT_FALSE(constant.has_errors) << ErrorsOf(constant.diag.Diagnostics());
  ElabFixture variable;
  Elaborate(
      std::format("{}module m;\n  int v;\n  c i(3, v);\nendmodule\n", kChecker),
      variable, "m");
  EXPECT_TRUE(ReportedError(variable.diag.Diagnostics(), kNonConstantRange, 3,
                            "7.4.1"));
  EXPECT_EQ(variable.diag.ErrorCount(), 1U)
      << ErrorsOf(variable.diag.Diagnostics());
}

TEST(PackedBoundNames, AVariableDeclaredLaterGivesNoConstant) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  logic [n:0] a;\n"
      "  int n;\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), kNonConstantRange, 2, "7.4.1"));
}

struct ShadowingDesign {
  std::string_view src;
  bool is_reported;
};

TEST(PackedBoundNames, TheInnermostDeclarationOfTheNameIsTheOneRead) {
  for (const ShadowingDesign& design : std::initializer_list<ShadowingDesign>{
           {.src = "localparam int n = 3;\n"
                   "module m;\n"
                   "  int n;\n"
                   "  logic [n:0] a;\n"
                   "endmodule\n",
            .is_reported = true},
           {.src = "localparam int n = 3;\n"
                   "module m;\n"
                   "  logic [n:0] a;\n"
                   "  int n;\n"
                   "endmodule\n",
            .is_reported = false},
           {.src = "module m #(parameter n = 3);\n"
                   "  logic [n:0] a;\n"
                   "  if (1) begin : g\n"
                   "    localparam n = 5.7;\n"
                   "  end\n"
                   "endmodule\n",
            .is_reported = false},
           {.src = "module m #(parameter n = 3);\n"
                   "  if (1) begin : g\n"
                   "    localparam n = 5.7;\n"
                   "  end\n"
                   "  if (1) begin : h\n"
                   "    logic [n:0] a;\n"
                   "  end\n"
                   "endmodule\n",
            .is_reported = false},
           {.src = "module m;\n"
                   "  typedef struct { int n; int k; } s_t;\n"
                   "  function int f(s_t s); return 3; endfunction\n"
                   "  int n;\n"
                   "  logic [f('{n: 3, k: 1}):0] a;\n"
                   "endmodule\n",
            .is_reported = false},
           {.src = "int n;\n"
                   "module m;\n"
                   "  localparam int n = 3;\n"
                   "  logic [n:0] a;\n"
                   "endmodule\n",
            .is_reported = false},
           {.src = "int n;\n"
                   "module m #(parameter int n = 3);\n"
                   "  logic [n:0] a;\n"
                   "endmodule\n",
            .is_reported = false},
           {.src = "package p;\n"
                   "  int n;\n"
                   "endpackage\n"
                   "module m;\n"
                   "  import p::*;\n"
                   "  localparam int n = 3;\n"
                   "  logic [n:0] a;\n"
                   "endmodule\n",
            .is_reported = false},
           {.src = "module m;\n"
                   "  localparam int n = 3;\n"
                   "  if (1) begin : g\n"
                   "    int n;\n"
                   "    logic [n:0] a;\n"
                   "  end\n"
                   "endmodule\n",
            .is_reported = true},
           {.src = "module m;\n"
                   "  int n;\n"
                   "  for (genvar n = 3; n < 4; n++) begin : g\n"
                   "    logic [n:0] a;\n"
                   "  end\n"
                   "endmodule\n",
            .is_reported = false},
           {.src = "module m;\n"
                   "  localparam int n = 3;\n"
                   "  function void f(int n);\n"
                   "    logic [n:0] a;\n"
                   "  endfunction\n"
                   "endmodule\n",
            .is_reported = true},
           {.src = "module m;\n"
                   "  int n;\n"
                   "  typedef enum { n0, n1 } e_t;\n"
                   "  logic [n1:0] a;\n"
                   "endmodule\n",
            .is_reported = false}}) {
    SCOPED_TRACE(design.src);
    const std::string kSrc(design.src);
    ElabFixture f;
    Elaborate(kSrc, f, "m");
    if (design.is_reported) {
      EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kNonConstantRange,
                                LineHolding(kSrc, "] a;"), "7.4.1"));
    }
    EXPECT_EQ(f.diag.ErrorCount(), design.is_reported ? 1U : 0U)
        << ErrorsOf(f.diag.Diagnostics());
  }
}

TEST(PackedBoundNames, AnOverrideIsJudgedInTheInstanceItReaches) {
  constexpr std::string_view kChild =
      "module c #(parameter R = 3, parameter X = 4'b0011);\n"
      "  localparam L = R + 1;\n"
      "  logic [R:0] a;\n"
      "  logic [X:0] b;\n"
      "  logic [L:0] d;\n"
      "  if (1) begin : g\n"
      "    logic [R:0] e;\n"
      "  end\n"
      "  function void f(logic [R:0] n); endfunction\n"
      "endmodule\n";
  struct Override {
    std::string_view instance;
    std::string_view message;
    std::vector<uint32_t> lines;
  };
  for (const Override& given : std::vector<Override>{
           {.instance = "c u();", .message = {}, .lines = {}},
           {.instance = "c #(.R(6)) u();", .message = {}, .lines = {}},
           {.instance = "c #(.R(5.7)) u();",
            .message = kNonConstantRange,
            .lines = {3, 5, 7, 9}},
           {.instance = "c #(.X(4'bx1)) u();",
            .message = kXzInRange,
            .lines = {4}}}) {
    SCOPED_TRACE(given.instance);
    ElabFixture f;
    Elaborate(
        std::format("{}module m;\n  {}\nendmodule\n", kChild, given.instance),
        f, "m");
    for (const uint32_t kLine : given.lines) {
      EXPECT_TRUE(
          ReportedError(f.diag.Diagnostics(), given.message, kLine, "7.4.1"));
    }
    EXPECT_EQ(f.diag.ErrorCount(), given.lines.size())
        << ErrorsOf(f.diag.Diagnostics());
  }
}

struct DefparamDesign {
  std::string_view default_value;
  std::string_view statement;
  std::string_view message;
};

TEST(PackedBoundNames, ADefparamsValueIsTheOneJudged) {
  constexpr std::string_view kUnpackedXz =
      "unpacked dimension range shall not contain x or z";
  for (const DefparamDesign& design : std::initializer_list<DefparamDesign>{
           {.default_value = "3", .statement = "", .message = {}},
           {.default_value = "3",
            .statement = "defparam m.i.P = 4'bx;",
            .message = kXzInRange},
           {.default_value = "3",
            .statement = "defparam i.P = X;",
            .message = kXzInRange},
           {.default_value = "3",
            .statement = "if (1) begin : g\n    localparam Z = 2'b0z;\n"
                         "    c j();\n    defparam j.P = Z;\n  end",
            .message = kXzInRange},
           {.default_value = "3",
            .statement = "defparam i.P = 2;",
            .message = {}},
           {.default_value = "4'bx",
            .statement = "defparam i.P = 2;",
            .message = {}},
           {.default_value = "3",
            .statement = "defparam i.P = 5.7;",
            .message = kNonConstantRange}}) {
    const std::string kSrc = std::format(
        "module c();\n"
        "  parameter P = {};\n"
        "  localparam Q = P + 1;\n"
        "  logic [P:0] a;\n"
        "  logic [Q:0] b;\n"
        "  logic [3:0] u [P:0];\n"
        "endmodule\n"
        "module m;\n"
        "  localparam X = 1'bz;\n"
        "  c i();\n"
        "  {}\n"
        "endmodule\n",
        design.default_value, design.statement);
    SCOPED_TRACE(kSrc);
    ElabFixture f;
    Elaborate(kSrc, f, "m");
    if (design.message.empty()) {
      EXPECT_FALSE(f.has_errors) << ErrorsOf(f.diag.Diagnostics());
      continue;
    }
    for (const uint32_t kLine : {4U, 5U}) {
      EXPECT_TRUE(
          ReportedError(f.diag.Diagnostics(), design.message, kLine, "7.4.1"));
    }
    if (design.message == kXzInRange) {
      EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kUnpackedXz, 6, "7.4.2"));
    }
  }
}

TEST(PackedBoundNames, ATwoStateParameterHoldsNoUnknownBitOfADefparam) {
  ElabFixture f;
  auto* design = Elaborate(
      "module c #(parameter int P = 3)();\n"
      "  logic [P:0] a;\n"
      "endmodule\n"
      "module m;\n"
      "  c i();\n"
      "  defparam i.P = 4'b1x1x;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors) << ErrorsOf(f.diag.Diagnostics());
}

constexpr std::string_view kSpecializedC =
    "class C #(parameter P = 3, parameter Q = P);\n"
    "  localparam L = P + 1;\n"
    "  logic [P:0] a;\n"
    "  logic [L:0] b;\n"
    "  logic [Q:0] c;\n"
    "  static function int f(); return 1; endfunction\n"
    "endclass\n";

struct Specializing {
  std::string_view before;
  std::string_view inside;
  std::string_view lines;
};

std::string LinesReported(const std::string& src, std::string_view message) {
  ElabFixture f;
  ElaborateSrc(src, f, "top");
  std::string lines;
  for (uint32_t line = 1; line <= 8; ++line) {
    if (ReportedError(f.diag.Diagnostics(), message, line, "7.4.1"))
      lines += static_cast<char>('0' + line);
  }
  return lines;
}

std::string WithValue(const Specializing& use, std::string_view value) {
  std::string src(kSpecializedC);
  for (std::string_view part :
       {use.before, std::string_view("module top;\n  "), use.inside,
        std::string_view("\nendmodule\n")}) {
    for (char c : part) {
      if (c == '@') {
        src += value;
      } else {
        src += c;
      }
    }
  }
  return src;
}

constexpr Specializing kSpecializations[] = {
    {.before = "", .inside = "C#(@) h;", .lines = "345"},
    {.before = "", .inside = "C#(.P(@)) h;", .lines = "345"},
    {.before = "", .inside = "C#(.Q(@)) h;", .lines = "5"},
    {.before = "", .inside = "C#(@, 2) h;", .lines = "34"},
    {.before = "", .inside = "typedef C#(@) CX; CX h;", .lines = "345"},
    {.before = "class E extends C#(@); endclass\n",
     .inside = "E h;",
     .lines = "345"},
    {.before = "class E #(parameter R = 1) extends C#(R); endclass\n",
     .inside = "E#(@) h;",
     .lines = "345"},
    {.before = "class E #(parameter R = 1); C#(R) h; C#(R) k; endclass\n",
     .inside = "E#(@) h;",
     .lines = "345"},
    {.before = "class E #(parameter R = 1); C#(2, R) h; endclass\n"
               "class F #(parameter S = 1); E#(S) h; endclass\n",
     .inside = "F#(@) h;",
     .lines = "5"},
    {.before = "module m #(parameter N = 1); C#(N) h; endmodule\n",
     .inside = "m #(@) u (); m #(2) v ();",
     .lines = "345"},
    {.before = "", .inside = "int i = C#(@)::f();", .lines = "345"}};

TEST(PackedBoundNames, ASpecializationsValueIsJudged) {
  for (const Specializing& use : kSpecializations) {
    for (std::string_view value : {"1'bx", "2'bz0"}) {
      const std::string kSrc = WithValue(use, value);
      EXPECT_EQ(LinesReported(kSrc, kXzInRange), use.lines) << kSrc;
    }
    const std::string kReal = WithValue(use, "5.7");
    EXPECT_EQ(LinesReported(kReal, kNonConstantRange), use.lines) << kReal;
    EXPECT_TRUE(ElabOk(WithValue(use, "2"))) << WithValue(use, "2");
  }
}

TEST(PackedBoundNames, ADefaultSpecializationsValueIsJudged) {
  const std::string kRealDefault =
      "class R #(parameter P = 5.7);\n  logic [P:0] a;\nendclass\n";
  EXPECT_TRUE(ElabOk(kRealDefault + "module top; R#(2) h; endmodule\n"));
  EXPECT_EQ(LinesReported(kRealDefault + "module top; R h; endmodule\n",
                          kNonConstantRange),
            "2");
}

TEST(PackedBoundNames, AParameterOfItsOwnTypeConvertsTheValue) {
  const std::string kTyped =
      "class T #(parameter int P = 3);\n  logic [P:0] a;\nendclass\n";
  for (std::string_view value : {"5.7", "1'bx", "2"}) {
    const std::string kSrc =
        std::format("{}module top; T#({}) h; endmodule\n", kTyped, value);
    EXPECT_TRUE(ElabOk(kSrc)) << kSrc;
  }
}

TEST(PackedBoundNames, ABoundReadingTwoParametersIsJudgedByBothDefaults) {
  const std::string kClass =
      "class G #(parameter P = 1'bx, parameter Q = P);\n"
      "  logic [P+Q:0] a;\n"
      "endclass\n"
      "class L #(parameter P = 3);\n"
      "  localparam R = P + 1'bz;\n"
      "  logic [R:0] a;\n"
      "endclass\n";
  EXPECT_EQ(LinesReported(kClass + "module top; G h; endmodule\n", kXzInRange),
            "26");
}

TEST(PackedBoundNames, AClassInAnotherReadsTheOuterClasssParameter) {
  const std::string kNested =
      "class O #(parameter P = 3);\n"
      "  class I #(parameter Q = P);\n"
      "  endclass\n"
      "  logic [I#()::Q:0] a;\n"
      "endclass\n";
  EXPECT_EQ(LinesReported(kNested + "module top; O#(1'bx) h; endmodule\n",
                          kXzInRange),
            "4");
  EXPECT_TRUE(ElabOk(kNested + "module top; O#(2) h; endmodule\n"));
}

TEST(PackedBoundNames, ADefaultReadsTheOuterNameOfALaterParameter) {
  EXPECT_TRUE(
      ElabOk("parameter Q = 1;\n"
             "class C #(parameter P = Q, parameter Q = 2);\n"
             "endclass\n"
             "module top; logic [C#(.Q(1'bx))::P:0] v; endmodule\n"));
  EXPECT_TRUE(
      ElabOk("parameter Q = 1;\n"
             "class C #(parameter P = Q, parameter Q = 4'bz);\n"
             "  localparam L = P;\n"
             "  logic [P:0] pv;\n"
             "  logic [L:0] lv;\n"
             "endclass\n"
             "module top;\n"
             "  C h;\n"
             "  logic [C#()::P:0] v;\n"
             "  logic [C#()::L:0] w;\n"
             "  logic u [0:C#()::P];\n"
             "endmodule\n"));
  EXPECT_EQ(LinesReported("parameter Q = 1'bx;\n"
                          "class C #(parameter P = Q, parameter Q = 2);\n"
                          "  logic [P:0] pv;\n"
                          "endclass\n"
                          "module top; C h; endmodule\n",
                          kXzInRange),
            "3");
}

TEST(PackedBoundNames, ASpecializationNamedByATypedefOrAPackageIsAccepted) {
  EXPECT_TRUE(
      ElabOk("package pk;\n"
             "  class E #(parameter P = 3);\n"
             "  endclass\n"
             "endpackage\n"
             "class C #(parameter P = 3);\n"
             "endclass\n"
             "typedef C#(2) CT;\n"
             "class D extends CT;\n"
             "endclass\n"
             "module top;\n"
             "  logic [CT::P:0] v;\n"
             "  logic [D::P:0] w;\n"
             "  logic [pk::E#(2)::P:0] u;\n"
             "endmodule\n"));
}

}  // namespace
