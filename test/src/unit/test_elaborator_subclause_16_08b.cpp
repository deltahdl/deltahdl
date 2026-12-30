#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

#include "common/diagnostic.h"
#include "fixture_elaborator.h"
#include "helpers_diagnostic_view.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string Involving(const std::string& name) {
  return "cyclic dependency among named sequences involving \"" + name + "\"";
}

uint32_t DeclLine(const std::string& src, const std::string& name) {
  const std::string kWithPorts = "sequence " + name + "(";
  return LineHolding(src, src.find(kWithPorts) != std::string::npos
                              ? kWithPorts
                              : "sequence " + name + ";");
}

struct CycleCase {
  std::string form;
  std::string outside;
  std::string items;
  std::vector<std::string> on_cycle;
};

std::string CycleSource(const CycleCase& c) {
  return c.outside +
         "module m;\n"
         "  bit clk, a, b;\n"
         "  " +
         c.items +
         "\n"
         "endmodule\n";
}

void ExpectCycle(const CycleCase& c) {
  SCOPED_TRACE(c.form);
  const std::string kSrc = CycleSource(c);
  ElabFixture f;
  ElaborateSrc(kSrc, f);
  for (const auto& name : c.on_cycle) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), Involving(name),
                              DeclLine(kSrc, name), "16.8"))
        << name;
  }
}

void ExpectNoCycle(const CycleCase& c) {
  SCOPED_TRACE(c.form);
  ElabFixture f;
  ElaborateSrc(CycleSource(c), f);
  for (const auto& diag : f.diag.Diagnostics()) {
    EXPECT_EQ(diag.message.find("cyclic dependency"), std::string::npos)
        << diag.message;
  }
}

const char kPair[] =
    "sequence s1(x); a ##1 x; endsequence\n"
    "  sequence s2(y); b ##1 y; endsequence\n  ";

std::string WithPair(const std::string& items) { return kPair + items; }

std::vector<CycleCase> DeclarationCycles() {
  return {
      {"an actual of an instance in a declaration",
       "",
       "sequence s3(x); a ##1 x; endsequence\n"
       "  sequence s4; a ##1 s3(s4); endsequence",
       {"s3", "s4"}},
      {"an instance with itself in its actual",
       "",
       WithPair("sequence t; s1(s1(a)); endsequence"),
       {"s1"}},
      {"nested actuals",
       "",
       WithPair("sequence t; s1(s2(s1(a))); endsequence"),
       {"s1", "s2"}},
      {"a matched actual",
       "",
       WithPair("sequence s5; @(posedge clk) s1(s5.matched); endsequence"),
       {"s1", "s5"}},
      {"a triggered actual",
       "",
       WithPair("sequence s5; @(posedge clk) s1(s5.triggered); endsequence"),
       {"s1", "s5"}},
      {"a clocking-event formal",
       "",
       "sequence se(ev); @(ev) a; endsequence\n"
       "  sequence w; se(w); endsequence",
       {"se", "w"}},
      {"a package-scoped instance",
       "package pk;\n  sequence s1(x); x; endsequence\nendpackage\n",
       "sequence s6; pk::s1(s6); endsequence",
       {"s6"}},
      {"two property declarations",
       "",
       WithPair("property p1; s1(s2(b)); endproperty\n"
                "  property p2; s2(s1(a)); endproperty"),
       {"s1", "s2"}},
      {"named binding",
       "",
       WithPair("sequence t; s1(.x(s2(.y(b)))) ##1 s2(.y(s1(.x(a)))); "
                "endsequence"),
       {"s1", "s2"}}};
}

TEST(SequenceCycle, ADeclarationsEdgesCloseACycle) {
  for (const auto& c : DeclarationCycles()) ExpectCycle(c);
}

const char kAssertedPair[] =
    "a1: assert property (@(posedge clk) s1(s2(b)));\n"
    "  a2: assert property (@(posedge clk) s2(s1(a)));";

std::vector<CycleCase> InstanceCycles() {
  return {{"two assertions", "", WithPair(kAssertedPair), {"s1", "s2"}},
          {"one assertion with nested actuals",
           "",
           WithPair("assert property (@(posedge clk) s1(s2(s1(a))));"),
           {"s1", "s2"}},
          {"one assertion with itself in its actual",
           "",
           WithPair("assert property (@(posedge clk) s1(s1(a)));"),
           {"s1"}},
          {"an assertion and a declaration",
           "",
           WithPair("assert property (@(posedge clk) s1(s2(b)));\n"
                    "  sequence t; s2(s1(a)); endsequence"),
           {"s1", "s2"}},
          {"a cover and an assume",
           "",
           WithPair("cover property (@(posedge clk) s1(s2(b)));\n"
                    "  assume property (@(posedge clk) s2(s1(a)));"),
           {"s1", "s2"}},
          {"procedural assertions",
           "",
           WithPair("initial assert property (@(posedge clk) s1(s2(b)));\n"
                    "  always @(posedge clk) assert property (s2(s1(a)));"),
           {"s1", "s2"}},
          {"two expect statements",
           "",
           WithPair("initial begin\n"
                    "    expect (@(posedge clk) s1(s2(b)));\n"
                    "    expect (@(posedge clk) s2(s1(a)));\n"
                    "  end"),
           {"s1", "s2"}},
          {"two event controls",
           "",
           WithPair("initial begin @(s1(s2(b))); @(s2(s1(a))); end"),
           {"s1", "s2"}},
          {"named binding in assertions",
           "",
           WithPair("assert property (@(posedge clk) s1(.x(s2(.y(b)))));\n"
                    "  assert property (@(posedge clk) s2(.y(s1(.x(a)))));"),
           {"s1", "s2"}}};
}

TEST(SequenceCycle, DISABLED_AnInstanceOutsideADeclarationAddsItsEdges) {
  for (const auto& c : InstanceCycles()) ExpectCycle(c);
}

std::string InterfaceHolding(const std::string& body) {
  return "interface ifc;\n  bit clk, a, b;\n  " + body + "\nendinterface\n";
}

std::string ProgramHolding(const std::string& body) {
  return "program pg;\n  bit clk, a, b;\n  " + body + "\nendprogram\n";
}

std::string CheckerHolding(const std::string& body) {
  return "checker ck(bit clk, bit a, bit b);\n  " + body + "\nendchecker\n";
}

std::vector<CycleCase> ElsewhereHolding(const std::string& body,
                                        const std::vector<std::string>& on) {
  return {{"interface", InterfaceHolding(body), "ifc i();", on},
          {"program", ProgramHolding(body), "pg p();", on},
          {"checker", CheckerHolding(body), "ck k(clk, a, b);", on}};
}

CycleCase InAGenerateBlock(const std::string& body,
                           const std::vector<std::string>& on) {
  return {"generate block", "", "if (1) begin : g\n    " + body + "\n  end",
          on};
}

TEST(SequenceCycle, DISABLED_EveryPlaceReportsAnAssertionCycle) {
  const std::string kBody = WithPair(kAssertedPair);
  for (const auto& c : ElsewhereHolding(kBody, {"s1", "s2"})) ExpectCycle(c);
  ExpectCycle(InAGenerateBlock(kBody, {"s1", "s2"}));
}

const char kBodyCycle[] =
    "sequence c1; a ##1 c2; endsequence\n"
    "  sequence c2; b ##1 c1; endsequence";

std::vector<CycleCase> PackageAndUnit(const std::string& body,
                                      const std::vector<std::string>& on) {
  return {{"package", "package pk;\n  bit a, b;\n  " + body + "\nendpackage\n",
           "", on},
          {"compilation unit", "bit a, b;\n" + body + "\n", "", on}};
}

TEST(SequenceCycle, ABodyCycleIsReportedInAnInterfaceProgramCheckerOrGenerate) {
  for (const auto& c : ElsewhereHolding(kBodyCycle, {"c1", "c2"})) {
    ExpectCycle(c);
  }
  ExpectCycle(InAGenerateBlock(kBodyCycle, {"c1", "c2"}));
}

TEST(SequenceCycle, DISABLED_ABodyCycleIsReportedInAPackageOrTheUnit) {
  for (const auto& c : PackageAndUnit(kBodyCycle, {"c1", "c2"})) {
    ExpectCycle(c);
  }
}

const char kBodyChain[] =
    "sequence c1; a ##1 b; endsequence\n"
    "  sequence c2; b ##1 c1; endsequence";

TEST(SequenceCycle, AnAcyclicGraphIsAccepted) {
  ExpectNoCycle({"a diamond through an actual",
                 "",
                 "sequence s3; a; endsequence\n"
                 "  sequence s1(x); a ##1 x; endsequence\n"
                 "  sequence s2; s1(s3) ##1 s3; endsequence\n"
                 "  sequence d1; s2 ##1 s3; endsequence",
                 {}});
  ExpectNoCycle({"one direction in two assertions",
                 "",
                 WithPair("assert property (@(posedge clk) s1(s2(b)));\n"
                          "  assert property (@(posedge clk) s1(s2(a)));"),
                 {}});
  ExpectNoCycle({"one direction in one assertion",
                 "",
                 WithPair("assert property (@(posedge clk) s1(s2(b)));"),
                 {}});
  for (const auto& c : ElsewhereHolding(kBodyChain, {})) ExpectNoCycle(c);
  for (const auto& c : PackageAndUnit(kBodyChain, {})) ExpectNoCycle(c);
  ExpectNoCycle(InAGenerateBlock(kBodyChain, {}));
}

TEST(SequenceCycle, DISABLED_OnlyTheSequencesOnTheCycleAreNamed) {
  const CycleCase kReaching = {"a sequence reaching a cycle",
                               "",
                               WithPair("sequence t; s1(b) ##1 b; endsequence\n"
                                        "  sequence u; s1(s1(a)); endsequence"),
                               {"s1"}};
  ExpectCycle(kReaching);
  ElabFixture f;
  ElaborateSrc(CycleSource(kReaching), f);
  for (const auto& diag : f.diag.Diagnostics()) {
    EXPECT_EQ(diag.message.find(Involving("t")), std::string::npos);
    EXPECT_EQ(diag.message.find(Involving("u")), std::string::npos);
  }
}

constexpr char kOmitted[] =
    "sequence instance omits an actual argument for a formal that has no "
    "default";

const char kOmitTakers[] =
    "sequence s(x, y); x ##1 y; endsequence\n"
    "  sequence sd(x, y = b); x ##1 y; endsequence\n"
    "  sequence sa(x = a, y = b); x ##1 y; endsequence\n"
    "  sequence d(q); a ##1 q; endsequence\n";

std::string OmitSource(const std::string& use) {
  return "module m;\n"
         "  bit clk, a, b;\n"
         "  " +
         std::string(kOmitTakers) + "  " + use + "\nendmodule\n";
}

void ExpectOmissionReported(const std::string& src, const std::string& use) {
  SCOPED_TRACE(use);
  ElabFixture f;
  ElaborateSrc(src, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kOmitted,
                            LineHolding(src, use), "16.8"));
}

void ExpectNoOmission(const std::string& src, const std::string& use) {
  SCOPED_TRACE(use);
  ElabFixture f;
  ElaborateSrc(src, f);
  EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), LineHolding(src, use)));
}

const char* const kShortInAnAssertion[] = {
    "assert property (@(posedge clk) s(a));",
    "assume property (@(posedge clk) s(a));",
    "cover property (@(posedge clk) s(a));",
    "cover sequence (@(posedge clk) s(a));",
    "restrict property (@(posedge clk) s(a));",
    "always @(posedge clk) assert property (s(a));",
    "sequence t; s(a); endsequence",
    "property p; s(a); endproperty",
    "assert property (@(posedge clk) a |-> s(a));",
    "assert property (@(posedge clk) d(s(a)));",
    "sequence dd(q = s(a)); q; endsequence",
    "initial wait (s(a).triggered);",
    "sequence u; @(posedge clk) a ##1 s(a).matched; endsequence",
    "initial @(s(a, )) $display(\"x\");",
    "initial @(s(, b)) $display(\"x\");",
    "initial @(s(.x(a))) $display(\"x\");",
    "assert property (@(posedge clk) s(.x(a)));",
    "initial @(s(.x(a), .y())) $display(\"x\");",
    "initial @(s) $display(\"x\");",
    "assert property (@(posedge clk) s);",
    "assert property (@(posedge clk) s(a, ));",
    "cover property (@(posedge clk) s(, b));",
    "assert property (@(posedge clk) s(.x(a), .y()));"};

TEST(SequenceActualOmission, AShortEventControlInAModuleIsReported) {
  const std::string kUse = "initial @(s(a)) $display(\"x\");";
  ExpectOmissionReported(OmitSource(kUse), kUse);
}

TEST(SequenceActualOmission, EveryOtherOmissionIsReported) {
  for (const char* use : kShortInAnAssertion) {
    ExpectOmissionReported(OmitSource(use), use);
  }
}

const char kShortEvent[] = "initial @(s(a)) $display(\"x\");";

struct OmitPlace {
  std::string place;
  std::string src;
  std::string use;
};

std::vector<OmitPlace> OmitPlaces() {
  const std::string kTakers = kOmitTakers;
  const std::string kEvent = kShortEvent;
  const std::string kAssert = "assert property (@(posedge clk) s(a));";
  return {
      {"interface",
       "interface ifc;\n  bit clk, a, b;\n  " + kTakers + "  " + kEvent +
           "\nendinterface\n"
           "module m;\n  ifc i();\nendmodule\n",
       kEvent},
      {"program",
       "program pg;\n  bit clk, a, b;\n  " + kTakers + "  " + kEvent +
           "\nendprogram\n",
       kEvent},
      {"generate block",
       "module m;\n  bit clk, a, b;\n  if (1) begin : g\n    " + kTakers +
           "    " + kEvent + "\n  end\nendmodule\n",
       kEvent},
      {"package sequence",
       "package pk;\n  sequence s(x, y); x ##1 y; endsequence\nendpackage\n"
       "module m;\n  bit clk, a, b;\n  initial @(pk::s(a)) $display(\"x\");\n"
       "endmodule\n",
       "initial @(pk::s(a))"},
      {"checker",
       "checker ck(bit clk, bit a, bit b);\n  " + kTakers + "  " + kAssert +
           "\nendchecker\n"
           "module m;\n  bit clk, a, b;\n  ck k(clk, a, b);\nendmodule\n",
       kAssert}};
}

TEST(SequenceActualOmission, AShortEventControlInAnInterfaceOrProgram) {
  for (const auto& placed : OmitPlaces()) {
    if (placed.place != "interface" && placed.place != "program") continue;
    SCOPED_TRACE(placed.place);
    ExpectOmissionReported(placed.src, placed.use);
  }
}

TEST(SequenceActualOmission, EveryOtherPlaceReportsAnOmission) {
  for (const auto& placed : OmitPlaces()) {
    if (placed.place == "interface" || placed.place == "program") continue;
    SCOPED_TRACE(placed.place);
    ExpectOmissionReported(placed.src, placed.use);
  }
}

TEST(SequenceActualOmission, EveryFormalGivenOrDefaultedIsAccepted) {
  for (const char* use :
       {"initial @(sd(a)) $display(\"x\");",
        "initial @(sd(a, )) $display(\"x\");",
        "initial @(sd(.x(a))) $display(\"x\");",
        "initial @(sd(.x(a), .y())) $display(\"x\");",
        "initial @(sa) $display(\"x\");", "initial @(s(a, b)) $display(\"x\");",
        "assert property (@(posedge clk) sd(a));",
        "assert property (@(posedge clk) sd(a, ));",
        "assert property (@(posedge clk) sd(.x(a)));",
        "assert property (@(posedge clk) sd(.x(a), .y()));",
        "assert property (@(posedge clk) sa);",
        "assert property (@(posedge clk) sd(a, a));",
        "assert property (@(posedge clk) sd(.x(a), .y(a)));",
        "assert property (@(posedge clk) s(.y(b), .x(a)));",
        "sequence t; s(a, b); endsequence",
        "initial wait (s(a, b).triggered);"}) {
    ExpectNoOmission(OmitSource(use), use);
  }
}

std::vector<uint32_t> OmissionLines(const DiagnosticView& diags) {
  std::vector<uint32_t> lines;
  for (const size_t kIndex : diags.Matching([](const Diagnostic& diag) {
         return diag.severity == DiagSeverity::kError;
       })) {
    EXPECT_EQ(diags[kIndex].message, kOmitted);
    EXPECT_EQ(diags[kIndex].subclause, "16.8");
    lines.push_back(diags[kIndex].loc.line);
  }
  std::ranges::sort(lines);
  return lines;
}

TEST(SequenceActualOmission, AnOmissionInsideALargerExpressionIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module m;
  bit clk, a, b;
  sequence s(x, y); x ##1 y; endsequence
  sequence takes(q); a ##1 q; endsequence
  sequence clocked(x, y); @(posedge clk) x ##1 y; endsequence
  property from_default(q = s(a)); q; endproperty
  sequence own_name(s = s(a)); s ##1 1; endsequence
  assert property (@(posedge clk) takes(.q(s(.y(b)))));
  assert property (@(posedge clk) s(a, b) or s(.x(a)));
  assert property (@(posedge clk) not s(a));
  assert property (@(posedge clk) a throughout s(b));
  assert property (@(posedge clk) first_match(s(a)));
  assert property (@(posedge clk) s(a)[*2]);
  assert property (@(posedge clk) if (a) s(b));
  assert property (@(posedge clk) s(a, b) ##1 s(b, ));
  initial expect (@(posedge clk) s(a));
  initial wait (clocked.triggered);
  initial begin
    @(clocked(a, b)) $display("given");
    @(clocked(, )) $display("empty");
    @(clocked()) $display("no actual");
  end
  clocking cb @(posedge clk);
    property in_a_clocking_block; s(a); endproperty
  endclocking
endmodule
)",
               f);
  EXPECT_EQ(OmissionLines(f.diag.Diagnostics()),
            (std::vector<uint32_t>{6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
                                   20, 21, 24}));
}

TEST(SequenceActualOmission, ANameThatIsNoInstanceOmitsNothing) {
  ElabFixture f;
  ElaborateSrc(R"(sequence u(x, y); x ##1 y; endsequence
sequence g(x, y); x ##1 y; endsequence
sequence p(x, y); x ##1 y; endsequence
module sub;
  bit v;
endmodule
module m;
  typedef struct { int s; int t; } record_t;
  typedef union tagged { int A; void B; } choice_t;
  bit clk, a, b;
  int n, q[$], r[$];
  record_t record;
  choice_t choice;
  sequence s(x, y); @(posedge clk) x ##1 y; endsequence
  sequence all(x = a, y = b); @(posedge clk) x ##1 y; endsequence
  sequence formal_of_a_sequence(s); @(posedge clk) s ##1 a; endsequence
  property formal_of_a_property(s); @(posedge clk) s; endproperty
  function automatic bit formal_of_a_function(bit s); return !s; endfunction
  sub u();
  if (1) begin : g
    bit v;
  end
  if (1) begin : h
    bit s, y;
    always @(posedge clk) y = s;
  end
  assert property (@(posedge clk) record.s > 0);
  assert property (formal_of_a_sequence(b));
  assert property (formal_of_a_property(b));
  assert property (@(posedge clk) formal_of_a_function(.s(b)));
  assert property (all);
  assert property (all());
  assert property (all(.y(a)));
  assert property (s(.y(b), .x(a)));
  initial wait (all.triggered);
  initial begin : p
    static int v = 1;
    n = p.v;
    disable p;
  end
  initial begin
    static bit s = 1;
    if (s) n = 1;
  end
  initial begin
    for (int s = 0; s < 2; s++) n = s;
    foreach (q[s]) n = s;
    r = q.find(s) with (s > 1);
    n = q.sum(s) with (s * 2);
    record = '{s: 1, t: 2};
    choice = tagged A 3;
    if (choice matches tagged A .s &&& s > 1) n = s;
    n = u.v + g.v + p.v;
  end
  initial begin
    static int w = 0;
    begin : s
      static int v = 1;
      disable s;
    end
    w = s.v;
  end
endmodule
)",
               f);
  EXPECT_EQ(OmissionLines(f.diag.Diagnostics()), std::vector<uint32_t>{});
}

TEST(SequenceActualOmission, AnIteratorOfAnArrayMethodOmitsNothing) {
  ElabFixture f;
  ElaborateSrc(R"(module m;
  bit clk, a, b;
  bit held [2];
  sequence s(x, y); @(posedge clk) x ##1 y; endsequence
  assert property (@(posedge clk) held.or(s) with (s));
  assert property (@(posedge clk) a |-> held.and(s) with (!s));
  assert property (s(a));
endmodule
)",
               f);
  EXPECT_EQ(OmissionLines(f.diag.Diagnostics()), (std::vector<uint32_t>{7}));
}

TEST(SequenceActualOmission, AnOmissionInTheConditionOfAClockIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module m;
  bit clk, a, b;
  sequence s(x, y); @(posedge clk) x ##1 y; endsequence
  assert property (@(posedge clk iff s(a).triggered) b);
  assert property (@(posedge clk iff s(a, b).triggered) b);
  initial @(posedge clk iff s(b).triggered) a = 1;
  initial @(posedge clk iff s(b, a).triggered) b = 1;
  sequence t(x); x ##1 x; endsequence
  assert property (@(posedge clk iff s(a).triggered) t(b));
  assert property (@(posedge clk iff s(a, b).triggered) t(b));
endmodule
)",
               f);
  EXPECT_EQ(OmissionLines(f.diag.Diagnostics()),
            (std::vector<uint32_t>{4, 6, 9}));
}

TEST(SequenceActualOmission, AClockOfTheAssertedPropertyKeepsItsOwnNames) {
  ElabFixture f;
  ElaborateSrc(R"(module m;
  bit clk, a, b;
  sequence s(x, y); @(posedge clk) x ##1 y; endsequence
  property p; @(posedge clk iff s(a, b).triggered) b; endproperty
  if (1) begin : g
    sequence s(x, y, z); @(posedge clk) x ##1 y ##1 z; endsequence
    assert property (p);
    assert property (s(a, b, a));
    assert property (s(a, b));
  end
endmodule
)",
               f);
  EXPECT_EQ(OmissionLines(f.diag.Diagnostics()), (std::vector<uint32_t>{9}));
}

}  // namespace
