#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_designs_reported.h"
#include "helpers_reported_error.h"

namespace {

enum class Reach : std::uint8_t { kEveryPlace, kNotAProgram, kNotAChecker };

struct AssertionForm {
  std::string_view name;
  std::string_view text;
  Reach reach = Reach::kEveryPlace;
};

constexpr std::string_view kPlaces[] = {
    "module",      "interface",     "program",      "checker",
    "generate if", "generate loop", "generate case"};

std::string Placed(std::string_view place, const std::string& body) {
  if (place == "generate if") {
    return "module m;\n  if (1) begin : g\n" + body + "  end\nendmodule\n";
  }
  if (place == "generate loop") {
    return "module m;\n  for (genvar i = 0; i < 1; i++) begin : g\n" + body +
           "  end\nendmodule\n";
  }
  if (place == "generate case") {
    return "module m;\n  case (1)\n    1: begin : g\n" + body +
           "    end\n  endcase\nendmodule\n";
  }
  if (place == "module") return "module m;\n" + body + "endmodule\n";
  const std::string kWord(place);
  return kWord + " w;\n" + body + "end" + kWord +
         "\nmodule m;\n  w u();\nendmodule\n";
}

std::string FormIn(std::string_view place, std::string_view text) {
  std::string form(text);
  const std::string_view kAlways = place == "checker" ? "always_ff" : "always";
  const size_t kAt = form.find("ALWAYS");
  if (kAt != std::string::npos) form.replace(kAt, 6, kAlways);
  return form;
}

uint32_t LineOfFirstLate(const std::string& source) {
  const std::string kAbove = source.substr(0, source.find("late"));
  return 1 + static_cast<uint32_t>(std::ranges::count(kAbove, '\n'));
}

class AssertionReadingALaterVariable
    : public ::testing::TestWithParam<AssertionForm> {
 protected:
  bool Reaches(std::string_view place) const {
    switch (GetParam().reach) {
      case Reach::kNotAProgram:
        return place != "program";
      case Reach::kNotAChecker:
        return place != "checker";
      default:
        return true;
    }
  }
};

TEST_P(AssertionReadingALaterVariable, IsReportedInEveryPlace) {
  for (std::string_view place : kPlaces) {
    if (!Reaches(place)) continue;
    const std::string kSource =
        Placed(place, "  logic ck, a;\n" + FormIn(place, GetParam().text) +
                          "  logic late;\n");
    SCOPED_TRACE(kSource);
    ElabFixture f;
    ElaborateSrc(kSource, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "'late' is used before its declaration",
                              LineOfFirstLate(kSource), "6.5"));
  }
}

TEST_P(AssertionReadingALaterVariable, DeclaredAboveIsAcceptedInEveryPlace) {
  for (std::string_view place : kPlaces) {
    if (!Reaches(place)) continue;
    const std::string kSource =
        Placed(place, "  logic ck, a;\n  logic late;\n" +
                          FormIn(place, GetParam().text));
    SCOPED_TRACE(kSource);
    EXPECT_TRUE(ElabOk(kSource));
  }
}

INSTANTIATE_TEST_SUITE_P(
    EveryAssertionForm, AssertionReadingALaterVariable,
    ::testing::Values(
        AssertionForm{"AssertProperty",
                      "  assert property (@(posedge ck) a ##1 late);\n"},
        AssertionForm{"AssumeProperty",
                      "  assume property (@(posedge ck) a ##1 late);\n"},
        AssertionForm{"CoverProperty",
                      "  cover property (@(posedge ck) a ##1 late);\n"},
        AssertionForm{"CoverSequence",
                      "  cover sequence (@(posedge ck) a ##1 late);\n"},
        AssertionForm{"RestrictProperty",
                      "  restrict property (@(posedge ck) a ##1 late);\n"},
        AssertionForm{"DisableIffCondition",
                      "  assert property (@(posedge ck) disable iff (late) "
                      "a);\n"},
        AssertionForm{"InstanceActualAsAnOperand",
                      "  property q(c, x); @(posedge c) x; endproperty\n"
                      "  assert property (q(ck, late));\n"},
        AssertionForm{"ConcurrentActionBlock",
                      "  assert property (@(posedge ck) a) else "
                      "$error(\"%0d\", late);\n"},
        AssertionForm{"ImmediateAssert", "  initial assert (late);\n"},
        AssertionForm{"ImmediateAssume", "  initial assume (late);\n"},
        AssertionForm{"ImmediateCover", "  initial cover (late);\n"},
        AssertionForm{"ImmediateActionBlock",
                      "  initial assert (a) else $error(\"%0d\", late);\n"},
        AssertionForm{"DeferredZeroInAProcedure",
                      "  initial assert #0 (late);\n"},
        AssertionForm{"DeferredFinalInAProcedure",
                      "  initial assert final (late);\n"},
        AssertionForm{"DeferredAssertItem", "  assert #0 (late);\n",
                      Reach::kNotAProgram},
        AssertionForm{"DeferredAssumeItem", "  assume #0 (late);\n",
                      Reach::kNotAProgram},
        AssertionForm{"DeferredCoverItem", "  cover #0 (late);\n",
                      Reach::kNotAProgram},
        AssertionForm{"DeferredFinalItem", "  assert final (late);\n",
                      Reach::kNotAProgram},
        AssertionForm{"ProceduralConcurrentInAnInitialBlock",
                      "  initial assert property (@(posedge ck) a ##1 "
                      "late);\n"},
        AssertionForm{"ProceduralConcurrentDisableIffCondition",
                      "  initial assert property (@(posedge ck) disable iff "
                      "(late) a);\n"},
        AssertionForm{"ExpectStatement",
                      "  initial expect (@(posedge ck) a ##1 late);\n",
                      Reach::kNotAChecker},
        AssertionForm{"ProceduralConcurrentInAnAlwaysBlock",
                      "  ALWAYS @(posedge ck) assert property (a ##1 "
                      "late);\n",
                      Reach::kNotAProgram}),
    [](const ::testing::TestParamInfo<AssertionForm>& info) {
      return std::string(info.param.name);
    });

struct SubroutineAssertion {
  std::string_view name;
  std::string_view statement;
  bool task_only = false;
};

struct SubroutineShape {
  std::string_view open;
  std::string_view close;
  bool is_task;
  bool in_a_class;
};

constexpr SubroutineShape kSubroutines[] = {
    {"  task t;\n", "  endtask\n", true, false},
    {"  function void f;\n", "  endfunction\n", false, false},
    {"  class k;\n  task t;\n", "  endtask\n  endclass\n", true, true},
    {"  class k;\n  function void f;\n", "  endfunction\n  endclass\n", false,
     true},
};

constexpr std::string_view kSubroutinePlaces[] = {
    "module", "interface", "program", "checker", "package", "unit"};

std::string PlacedAnywhere(std::string_view place, const std::string& body) {
  if (place == "package") {
    return "package p;\n" + body + "endpackage\nmodule m;\nendmodule\n";
  }
  if (place == "unit") return body + "module m;\nendmodule\n";
  return Placed(place, body);
}

bool HoldsSubroutine(std::string_view place, const SubroutineShape& shape) {
  return place != "checker" || (!shape.is_task && !shape.in_a_class);
}

class AssertionInASubroutine
    : public ::testing::TestWithParam<SubroutineAssertion> {
 protected:
  bool Reaches(std::string_view place, const SubroutineShape& shape) const {
    return HoldsSubroutine(place, shape) &&
           (shape.is_task || !GetParam().task_only);
  }

  std::string Subroutine(const SubroutineShape& shape) const {
    return std::string(shape.open) + "    " +
           std::string(GetParam().statement) + "\n" + std::string(shape.close);
  }
};

TEST_P(AssertionInASubroutine, ReadingAVariableDeclaredBelowIsReported) {
  for (std::string_view place : kSubroutinePlaces) {
    for (const SubroutineShape& shape : kSubroutines) {
      if (!Reaches(place, shape)) continue;
      const std::string kSource = PlacedAnywhere(
          place, "  logic ck;\n" + Subroutine(shape) + "  logic late;\n");
      SCOPED_TRACE(kSource);
      ElabFixture f;
      ElaborateSrc(kSource, f);
      EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                                "'late' is used before its declaration",
                                LineOfFirstLate(kSource), "6.5"));
    }
  }
}

TEST_P(AssertionInASubroutine, AVariableDeclaredAboveIsAccepted) {
  for (std::string_view place : kSubroutinePlaces) {
    for (const SubroutineShape& shape : kSubroutines) {
      if (!Reaches(place, shape)) continue;
      const std::string kSource = PlacedAnywhere(
          place, "  logic ck;\n  logic late;\n" + Subroutine(shape));
      SCOPED_TRACE(kSource);
      EXPECT_TRUE(ElabOk(kSource));
    }
  }
}

INSTANTIATE_TEST_SUITE_P(
    EveryAssertionASubroutineHolds, AssertionInASubroutine,
    ::testing::Values(
        SubroutineAssertion{"ImmediateAssert", "assert (late);"},
        SubroutineAssertion{"ImmediateAssume", "assume (late);"},
        SubroutineAssertion{"ImmediateCover", "cover (late);"},
        SubroutineAssertion{"ImmediateActionBlock",
                            "assert (ck) else $error(\"%0d\", late);"},
        SubroutineAssertion{"DeferredZero", "assert #0 (late);"},
        SubroutineAssertion{"DeferredFinal", "assert final (late);"},
        SubroutineAssertion{"ExpectStatement",
                            "expect (@(posedge ck) ck ##1 late);", true}),
    [](const ::testing::TestParamInfo<SubroutineAssertion>& info) {
      return std::string(info.param.name);
    });

constexpr std::string_view kOwnNamesOfTheVariable[] = {
    "  function void f(input logic late);\n    assert (late);\n"
    "  endfunction\n",
    "  function void f;\n    logic late;\n    assert (late);\n"
    "  endfunction\n",
    "  task t;\n    begin\n      logic late;\n      assert #0 (late);\n"
    "    end\n  endtask\n",
    "  class k;\n  function void f(input logic late);\n    assert (late);\n"
    "  endfunction\n  endclass\n",
};

TEST(AssertionInASubroutineNames, ItsOwnFormalOrLocalIsNoUseOfTheVariable) {
  for (std::string_view place : kSubroutinePlaces) {
    for (std::string_view subroutine : kOwnNamesOfTheVariable) {
      const bool kTaskOrClass =
          subroutine.starts_with("  task") || subroutine.starts_with("  class");
      if (place == "checker" && kTaskOrClass) continue;
      const std::string kSource =
          PlacedAnywhere(place, std::string(subroutine) + "  logic late;\n");
      SCOPED_TRACE(kSource);
      EXPECT_TRUE(ElabOk(kSource));
    }
  }
}

TEST(NetBehindAnExplicitPort, IsNotAssignedByAProcedure) {
  ElabFixture f;
  ElaborateSrc(R"(module mid(.w(x));
  output x;
  initial x = 1;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "net 'x' cannot be the target of a procedural assignment", 3, "10.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(NetBehindAnExplicitPort, AVariableThereTakesOneDriver) {
  ElabFixture f;
  ElaborateSrc(R"(module drv(output o);
  assign o = 0;
endmodule
module mid(.v(y));
  output y;
  logic y;
  assign y = 1;
  drv d(.o(y));
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "variable 'y' driven by both output port and continuous assignment", 8,
      "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(PartOfAnInputVariable, IsAssignedByThePortAlone) {
  ExpectEachReported("6.5", {
                                {R"(module mid(input var logic [1:0] x);
  assign x[1] = 1;
endmodule
)",
                                 "'x[1]' is assigned by an input port and "
                                 "cannot be the target of an assignment",
                                 2},
                                {R"(module mid(.w(x[0]));
  input [1:0] x;
  logic [1:0] x;
  assign x[1] = 1;
endmodule
)",
                                 "'x[1]' is assigned by an input port and "
                                 "cannot be the target of an assignment",
                                 4},
                                {R"(module mid(input .w(x[0]));
  logic [1:0] x;
  assign x[0] = 1;
endmodule
)",
                                 "'x[0]' is assigned by an input port and "
                                 "cannot be the target of an assignment",
                                 3},
                                {R"(module mid(input .w(x[0]));
  logic [1:0] x;
  initial x[0] = 1;
endmodule
)",
                                 "'x[0]' is assigned by an input port and "
                                 "cannot be the target of an assignment",
                                 3},
                                {R"(module mid(input .w(x[0]));
  logic [1:0] x;
  assign x = 1;
endmodule
)",
                                 "'x' is assigned by an input port and cannot "
                                 "be the target of an assignment",
                                 3},
                            });
}

TEST(VariableOfAnotherScope, TakesOneContinuousAssignment) {
  ExpectEachReported(
      "6.5",
      {
          {R"(interface bus;
  logic o;
endinterface
module t;
  bus b();
  assign b.o = 1;
  assign b.o = 0;
endmodule
)",
           "multiple continuous assignments drive overlapping element 'b.o'",
           7},
          {R"(interface bus;
  logic o;
endinterface
module m(bus b);
  assign b.o = 1;
  assign b.o = 0;
endmodule
module t;
  bus b();
  m u(b);
endmodule
)",
           "multiple continuous assignments drive overlapping element 'b.o'",
           6},
          {R"(module t;
  case (2)
    1: begin : g
      logic n;
    end
    default: begin : g
      logic o;
    end
  endcase
  assign g.o = 1;
  assign g.o = 0;
endmodule
)",
           "multiple continuous assignments drive overlapping element 'g.o'",
           11},
          {R"(module t;
  struct {logic o;} g;
  wire g_o;
  assign g_o = 1;
  assign g.o = 1;
  assign g.o = 0;
endmodule
)",
           "multiple continuous assignments drive overlapping element 'g.o'",
           6},
          {R"(logic [1:0] o;
module t;
  assign $unit::o[1] = 1;
  assign $unit::o[1] = 0;
endmodule
)",
           "multiple continuous assignments drive overlapping element "
           "'$unit::o[1]'",
           4},
      });
}

TEST(PartOfAVariableAtAnOutputPort, TakesNoOtherContinuousAssignment) {
  ExpectEachReported(
      "6.5",
      {
          {R"(module m(output wire o);
  assign o = 1;
endmodule
module t;
  logic [1:0] v;
  m u(.o(v[0]));
  m w(.o(v[0]));
endmodule
)",
           "multiple continuous assignments drive overlapping element 'v[0]'",
           7},
          {R"(module m(output wire o);
  assign o = 1;
endmodule
module t;
  struct packed {logic a, b;} v;
  m u(.o(v.a));
  m w(.o(v.a));
endmodule
)",
           "multiple continuous assignments drive overlapping element 'v.a'",
           7},
          {R"(module m(output wire o);
  assign o = 1;
endmodule
module t;
  logic [1:0] v;
  m u(.o(v[0]));
  assign v[0] = 0;
endmodule
)",
           "multiple continuous assignments drive overlapping element 'v[0]'",
           7},
          {R"(module m(output wire [1:0] o);
  assign o = 1;
endmodule
module t;
  logic [1:0] v;
  m u(.o(v));
  assign v[0] = 0;
endmodule
)",
           "multiple continuous assignments drive overlapping element 'v[0]'",
           7},
          {R"(module m(output wire [1:0] o);
  assign o = 1;
endmodule
module t;
  logic [1:0] v;
  logic [1:0] w;
  m u(.o({v[0], w[1]}));
  m x(.o({w[0], v[0]}));
endmodule
)",
           "multiple continuous assignments drive overlapping element 'v[0]'",
           8},
          {R"(module m(output wire o);
  assign o = 1;
endmodule
module t;
  logic [1:0] v;
  m u[2](.o(v[0]));
endmodule
)",
           "multiple continuous assignments drive overlapping element 'v[0]'",
           6},
          {R"(module m(output wire o);
  assign o = 1;
endmodule
interface bus;
  logic o;
endinterface
module t;
  bus b();
  m u(.o(b.o));
  m v(.o(b.o));
endmodule
)",
           "multiple continuous assignments drive overlapping element 'b.o'",
           10},
          {R"(module m(output wire o);
  assign o = 1;
endmodule
interface bus;
  logic o;
endinterface
module t;
  bus b();
  m u(.o(b.o));
  assign b.o = 0;
endmodule
)",
           "multiple continuous assignments drive overlapping element 'b.o'",
           10},
      });
}

TEST(PartOfAVariableAtAnOutputPort, TakesNoProceduralAssignment) {
  ExpectEachReported(
      "10.3.2",
      {
          {R"(module m(output wire o);
  assign o = 1;
endmodule
module t;
  logic [1:0] v;
  m u(.o(v[0]));
  initial v[0] = 0;
endmodule
)",
           "element 'v[0]' has both a continuous assignment and a procedural "
           "assignment",
           6},
          {R"(module m(output wire o);
  assign o = 1;
endmodule
module t;
  logic [1:0] v;
  m u(.o(v[0]));
  always_comb v[0] = 0;
endmodule
)",
           "variable 'v[0]' driven by always_comb and continuous assignment",
           7},
      });
}

TEST(OneBitByTwoNames, ASelectAndAMember) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  struct packed { logic [1:0] a; logic b; } s;
  assign s[0] = 1;
  assign s.b = 0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 's.b'", 4,
      "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(OneBitByTwoNames, ASelectAndAMemberOfAnElement) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  struct packed { logic [1:0] a; logic b; } [1:0] v;
  assign v[1][0] = 1;
  assign v[1].b = 0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 'v[1].b'", 4,
      "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(OneBitByTwoNames, ElementsAndAMemberOfOne) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  struct packed { logic [1:0] a; logic b; } [1:0] v;
  assign v[1:0] = 0;
  assign v[1].b = 0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 'v[1].b'", 4,
      "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(OneBitByTwoNames, ASelectAndAMemberOfAMember) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  struct packed { struct packed { logic c, d; } a; logic b; } s;
  assign s.a[1] = 1;
  assign s.a.c = 0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 's.a.c'", 4,
      "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(OneBitByTwoNames, AnInputPortAndAMember) {
  ElabFixture f;
  ElaborateSrc(R"(module m(input .p(s[0]));
  struct packed { logic [1:0] a; logic b; } s;
  assign s.b = 1;
endmodule
module t;
  logic x;
  m u(x);
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "'s.b' is assigned by an input port and cannot be the target of an "
      "assignment",
      3, "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(OneBitByTwoNames, TwoContinuousOnesToAStaticProperty) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  typedef struct packed { logic [1:0] a; logic b; } st;
  class C;
    static st s;
  endclass
  C h;
  assign h.s[0] = 1;
  assign h.s.b = 0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 'h.s.b'", 8,
      "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(OneBitByTwoNames, TwoMembersOfAPackedUnion) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  union packed { logic [3:0] n; logic [1:0][1:0] p; } u;
  assign u.n[0] = 1;
  assign u.p[0] = 0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 'u.p[0]'", 4,
      "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(OneBitByTwoNames, TwoMembersOfAnUnpackedUnion) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  union { int i; logic [7:0] b; } u;
  assign u.i = 1;
  assign u.b = 0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 'u.b'", 4,
      "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(OneBitByTwoNames, TheFirstMembersOfTwoStructuresOfAUnion) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  typedef struct { byte x; byte y; } pair;
  typedef struct { byte p; byte q; byte r; } three;
  typedef union { pair a; three b; } either;
  either u;

  assign u.a.x = 1;
  assign u.b.p = 2;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 'u.b.p'", 8,
      "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(OneBitByTwoNames, AVariableOfTheUnit) {
  ElabFixture f;
  ElaborateSrc(R"(struct packed { logic [1:0] a; logic b; } s;
module t;
  assign s[0] = 1;
  assign s.b = 0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 's.b'", 4,
      "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(OneBitByTwoNames, AVariableOfANamedPackage) {
  ElabFixture f;
  ElaborateSrc(R"(package p;
  struct packed { logic [1:0] a; logic b; } s;
endpackage
module t;
  assign p::s[0] = 1;
  assign p::s.b = 0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 'p.s.b'", 6,
      "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(OneBitByTwoNames, AnImportedVariable) {
  ElabFixture f;
  ElaborateSrc(R"(package p;
  struct packed { logic [1:0] a; logic b; } s;
endpackage
module t;
  import p::*;
  assign s[0] = 1;
  assign s.b = 0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 's.b'", 7,
      "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(OneBitByTwoNames, AnInitialWritesPartOfTheSelect) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  struct packed { logic [1:0] a; logic b; } s;
  assign s[2:1] = 0;
  initial s.a[0] = 1;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "element 's[1:2]' has both a continuous assignment and a procedural "
      "assignment",
      3, "10.3.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(OneBitByTwoNames, AnInitialWritesTheMemberAPortDrives) {
  ElabFixture f;
  ElaborateSrc(R"(module d(output logic o);
  assign o = 1;
endmodule
module t;
  struct packed { logic [1:0] a; logic b; } s;
  d u(s[0]);
  initial s.b = 0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "element 's[0]' has both a continuous assignment and a procedural "
      "assignment",
      6, "10.3.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(OneBitByTwoNames, TwoAlwaysCombProcedures) {
  ElabFixture f;
  ElaborateSrc(R"(module t(input logic i);
  struct packed { logic [1:0] a; logic b; } s;
  always_comb s.b = i;
  always_comb s[1:0] = {i, i};
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 's.b' driven by multiple "
                            "always_comb/always_latch/always_ff processes",
                            4, "9.2.2.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(VariableOutsideModules, ItsBareNameAndUnitStandForOne) {
  ElabFixture f;
  ElaborateSrc(R"(logic x;
module t;
  assign x = 0;
  assign $unit::x = 1;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "multiple continuous assignments to 'x'", 4,
                            "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(VariableOutsideModules, AnInstanceOfItsNameIsAnother) {
  ElabFixture f;
  ElaborateSrc(R"(typedef struct packed { logic a; logic b; } two;
two s;
module low;
  logic b;
endmodule
module mid;
  assign s.b = 1;
  assign s.a = 0;
endmodule
module t;
  low s();
  mid m();
  assign s.b = 0;
endmodule
)",
               f);
  EXPECT_FALSE(f.has_errors);
}

TEST(LetNamedAboveALocalVariable, IsNoUseOfTheVariableInABlock) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  initial begin
    let l = 5;
    begin
      automatic int y = l;
      int l;
      l = y;
    end
  end
endmodule
)",
               f);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(LetNamedAboveALocalVariable, IsReportedWhenTheLetStandsBelowToo) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  int x;
  if (1) begin : g
    initial x = l;
    int l;
  end
  let l = 5;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'l' is used before its declaration", 4, "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(AssertionAboveALocalVariable, MayNameASequenceOfTheModule) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  logic clk, a;
  sequence s;
    a;
  endsequence
  if (1) begin : g
    assert property (@(posedge clk) s);
    logic s;
  end
endmodule
)",
               f);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(AssertionAboveALocalVariable, MayNameAPropertyOfTheModule) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  logic clk, a;
  property p;
    a;
  endproperty
  if (1) begin : g
    assert property (@(posedge clk) p);
    logic p;
  end
endmodule
)",
               f);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(AssertionAboveALocalVariable, MayNameASequenceOfAnOuterBlock) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  logic clk, a;
  if (1) begin : g
    sequence s;
      a;
    endsequence
    if (1) begin : n
      assert property (@(posedge clk) s);
      logic s;
    end
  end
endmodule
)",
               f);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(AssertionAboveALocalVariable, MayNameASequenceOfTheModuleInAProcedure) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  logic clk, a;
  sequence s;
    a;
  endsequence
  if (1) begin : g
    initial assert property (@(posedge clk) s);
    logic s;
  end
endmodule
)",
               f);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(EventControlAboveALocalVariable, MayNameASequenceOfTheModule) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  logic clk, a;
  sequence s;
    @(posedge clk) a;
  endsequence
  if (1) begin : g
    initial @(s) $display("end");
    logic s;
  end
endmodule
)",
               f);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

}  // namespace
