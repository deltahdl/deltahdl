#include <gtest/gtest.h>

#include <format>
#include <string>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_sampling_bench.h"

using namespace delta;

namespace {

std::string InstanceBench(const std::string& outside,
                          const std::string& items) {
  return outside +
         "module top;\n"
         "  logic clk = 0, a = 1, b = 0;\n"
         "  always #5 clk = ~clk;\n"
         "  initial begin #22 b = 1; #20 a = 0; #30 $finish; end\n"
         "  " +
         items +
         "\n"
         "endmodule\n";
}

std::string Covered(const std::string& tag, const std::string& seq) {
  return "cover property (@(posedge clk) " + seq + ") $display(\"" + tag +
         " %0t\", $time);";
}

TEST(SequenceInstanceUse, AnInstanceStandsWhereverASequenceExprMay) {
  const std::string kSrc = InstanceBench(
      "",
      "sequence s; b ##1 a; endsequence\n"
      "  sequence t; s ##1 b; endsequence\n"
      "  property p; s ##1 b; endproperty\n  " +
          Covered("plain", "s") + "\n  " + Covered("delay", "s ##1 b") +
          "\n  " + Covered("and", "s and b") + "\n  " +
          Covered("or", "s or (a && !b)") + "\n  " +
          Covered("intersect", "s intersect (b ##1 b)") + "\n  " +
          Covered("throughout", "b throughout s") + "\n  " +
          Covered("within", "s within (a ##1 b ##1 1)") + "\n  " +
          Covered("repeat", "s [*1:2]") + "\n  " +
          Covered("first", "first_match(s)") + "\n  " + Covered("body", "t") +
          "\n  " +
          "cover property (@(posedge clk) p) $display(\"prop %0t\", "
          "$time);");
  ExpectLines(kSrc, "plain ", "35");
  ExpectLines(kSrc, "delay ", "45");
  ExpectLines(kSrc, "and ", "35");
  ExpectLines(kSrc, "or ", "5 15 35");
  ExpectLines(kSrc, "intersect ", "35");
  ExpectLines(kSrc, "throughout ", "35");
  ExpectLines(kSrc, "within ", "35 45");
  ExpectLines(kSrc, "repeat ", "35");
  ExpectLines(kSrc, "first ", "35");
  ExpectLines(kSrc, "body ", "45");
  ExpectLines(kSrc, "prop ", "45");
}

const char kForwardPair[] =
    "sequence t(p, q); u(p, q) ##1 p; endsequence\n"
    "  sequence u(p, q); p ##1 q; endsequence";

struct NamedPlace {
  std::string place;
  std::string outside;
  std::string items;
};

std::vector<NamedPlace> ForwardPlaces() {
  const std::string kPair = kForwardPair;
  const std::string kUse = Covered("fwd", "t(b, a)");
  return {{"module", "", kPair + "\n  " + kUse},
          {"interface", "interface ifc;\n  " + kPair + "\nendinterface\n",
           "ifc i();\n  " + Covered("fwd", "i.t(b, a)")},
          {"program",
           "program pg(input logic clk, a, b);\n  " + kPair + "\n  " + kUse +
               "\nendprogram\n",
           "pg g(clk, a, b);"},
          {"checker",
           "checker ck(logic clk, logic a, logic b);\n  " + kPair + "\n  " +
               kUse + "\nendchecker\n",
           "ck k(clk, a, b);"},
          {"package by name", "package pk;\n  " + kPair + "\nendpackage\n",
           Covered("fwd", "pk::t(b, a)")},
          {"package by import", "package pk;\n  " + kPair + "\nendpackage\n",
           "import pk::*;\n  " + kUse},
          {"generate", "",
           "if (1) begin : g\n    " + kPair + "\n    " + kUse + "\n  end"}};
}

TEST(SequenceInstanceUse, AnInstanceMayPrecedeItsDeclarationAnywhere) {
  for (const auto& placed : ForwardPlaces()) {
    SCOPED_TRACE(placed.place);
    ExpectLines(InstanceBench(placed.outside, placed.items), "fwd ", "45");
  }
}

std::string ClockingPair(const std::string& pair) {
  return InstanceBench("", "clocking cb @(posedge clk);\n    " + pair +
                               "\n  endclocking\n  " +
                               Covered("fwd", "cb.t(b, a)"));
}

TEST(SequenceInstanceUse, DISABLED_AClockingBlockInstanceMayPrecedeItsDecl) {
  ExpectLines(ClockingPair(kForwardPair), "fwd ", "45");
}

TEST(SequenceInstanceUse, DISABLED_AClockingBlockBodyInstantiatesASibling) {
  ExpectLines(ClockingPair("sequence u(p, q); p ##1 q; endsequence\n"
                           "    sequence t(p, q); u(p, q) ##1 p; endsequence"),
              "fwd ", "45");
}

TEST(SequenceInstanceUse, AClockingBlockBodyInstantiatesAModuleSequence) {
  ExpectLines(
      "module top;\n"
      "  logic clk = 0, a = 1, b = 0;\n"
      "  always #5 clk = ~clk;\n"
      "  initial begin #22 b = 1; #20 a = 0; #30 $finish; end\n"
      "  sequence u(p, q); p ##1 q; endsequence\n"
      "  clocking cb @(posedge clk);\n"
      "    sequence t(p, q); u(p, q) ##1 p; endsequence\n"
      "  endclocking\n"
      "  cover property (@(posedge clk) cb.t(b, a)) $display(\"fwd %0t\", "
      "$time);\n"
      "endmodule\n",
      "fwd ", "45");
}

TEST(SequenceInstanceUse, DISABLED_AUnitInstanceMayPrecedeItsDeclaration) {
  ExpectLines(InstanceBench(std::string(kForwardPair) + "\n",
                            Covered("fwd", "t(b, a)")),
              "fwd ", "45");
}

struct InstanceName {
  std::string form;
  std::string outside;
  std::string items;
  std::string instance;
};

const char kClocked[] = "sequence s; @(posedge clk) b ##1 a; endsequence";

std::vector<InstanceName> InstanceNames() {
  const std::string kOwn = kClocked;
  const std::string kPackage =
      "package pk;\n"
      "  sequence s(c, x, y); @(posedge c) x ##1 y; endsequence\n"
      "endpackage\n";
  return {{"simple name", "", kOwn, "s"},
          {"the design element's name", "", kOwn, "top.s"},
          {"a generate block's name", "",
           "if (1) begin : g\n    " + kOwn + "\n  end", "g.s"},
          {"a path through a generate block", "",
           "if (1) begin : g\n    " + kOwn + "\n  end", "top.g.s"},
          {"a clocking block's name", "",
           "clocking cb @(posedge clk);\n    sequence s; b ##1 a; endsequence\n"
           "  endclocking",
           "cb.s"},
          {"an interface instance's name",
           "interface ifc(input logic clk);\n"
           "  sequence s(x, y); @(posedge clk) x ##1 y; endsequence\n"
           "endinterface\n",
           "ifc u(clk);", "u.s(b, a)"},
          {"a package scope", kPackage, "", "pk::s(clk, b, a)"}};
}

std::string EveryUse(const std::string& instance) {
  return Covered("cover", instance) + "\n  " + "initial begin wait (" +
         instance + ".triggered); $display(\"trig %0t\", $time); end\n  " +
         "cover property (@(negedge clk) " + instance +
         ".matched) $display(\"matched %0t\", $time);\n  " +
         "initial begin @(" + instance +
         "); $display(\"event %0t\", $time); end";
}

void ExpectEveryUse(const std::string& src) {
  ExpectLines(src, "cover ", "35");
  ExpectLines(src, "trig ", "35");
  ExpectLines(src, "matched ", "40");
  ExpectLines(src, "event ", "35");
}

std::string UsedThrough(const InstanceName& named) {
  return InstanceBench(named.outside,
                       named.items + "\n  " + EveryUse(named.instance));
}

TEST(SequenceInstanceUse, ASimpleNameServesEveryUse) {
  ExpectEveryUse(UsedThrough(InstanceNames().front()));
}

TEST(SequenceInstanceUse, DISABLED_EveryNameServesEveryUse) {
  for (const auto& named : InstanceNames()) {
    SCOPED_TRACE(named.form);
    ExpectEveryUse(UsedThrough(named));
  }
}

TEST(SequenceInstanceUse, AScopeOrInstanceNameStandsInAnAssertion) {
  for (const auto& named : InstanceNames()) {
    if (named.instance.find("::") == std::string::npos &&
        named.instance.rfind("cb.", 0) != 0 &&
        named.instance.rfind("u.", 0) != 0) {
      continue;
    }
    SCOPED_TRACE(named.form);
    ExpectLines(UsedThrough(named), "cover ", "35");
  }
}

TEST(SequenceInstanceUse, DISABLED_TheUnitScopeServesEveryUse) {
  ExpectEveryUse(
      InstanceBench("sequence s(c, x, y); @(posedge c) x ##1 y; endsequence\n",
                    EveryUse("$unit::s(clk, b, a)")));
}

const char kDefaulted[] =
    "sequence sd(x, y = b); x ##1 y; endsequence\n"
    "  sequence sa(x = b, y = a); x ##1 y; endsequence\n  ";

TEST(SequenceActualBinding,
     AnOmittedActualTakesTheDefaultAndAGivenOneReplacesIt) {
  const std::string kSrc = InstanceBench(
      "", kDefaulted + Covered("short", "sd(a)") + "\n  " +
              Covered("slot", "sd(a, )") + "\n  " +
              Covered("named", "sd(.x(a))") + "\n  " +
              Covered("emptyn", "sd(.x(a), .y())") + "\n  " +
              Covered("all", "sa()") + "\n  " + Covered("over", "sd(a, a)") +
              "\n  " + Covered("overn", "sd(.x(a), .y(a))") + "\n  " +
              Covered("overs", "sa(.y(b))"));
  ExpectLines(kSrc, "short ", "25 35 45");
  ExpectLines(kSrc, "slot ", "25 35 45");
  ExpectLines(kSrc, "named ", "25 35 45");
  ExpectLines(kSrc, "emptyn ", "25 35 45");
  ExpectLines(kSrc, "all ", "35");
  ExpectLines(kSrc, "over ", "15 25 35");
  ExpectLines(kSrc, "overn ", "15 25 35");
  ExpectLines(kSrc, "overs ", "35 45 55 65");
}

std::string CoveredAlone(const std::string& tag, const std::string& seq) {
  return "cover property (" + seq + ") $display(\"" + tag + " %0t\", $time);";
}

TEST(SequenceActualBinding, AnOmittedActualInAChainTakesItsDefault) {
  const std::string kSrc = InstanceBench(
      "", std::string(kDefaulted) +
              "sequence sf(x = a, y); x ##1 y; endsequence\n"
              "  sequence sm(x, y = b, z); x ##1 y ##1 z; endsequence\n"
              "  sequence st(x = a, y = b, z); x ##1 y ##1 z; endsequence\n  " +
              Covered("first", "sf(, b) ##1 b") + "\n  " +
              Covered("middle", "sm(a, , a) ##1 b") + "\n  " +
              Covered("both", "st(, , a) ##1 b") + "\n  " +
              Covered("named", "sm(.y(), .z(a), .x(a)) ##1 b") + "\n  " +
              Covered("last", "sd(a, ) ##1 !a") + "\n  " +
              Covered("ending", "sd(.x(a), .y()) ##1 !a") + "\n  " +
              Covered("inner", "a ##1 sf(, b ##1 a)"));
  ExpectLines(kSrc, "first ", "35 45 55");
  ExpectLines(kSrc, "middle ", "45");
  ExpectLines(kSrc, "both ", "45");
  ExpectLines(kSrc, "named ", "45");
  ExpectLines(kSrc, "last ", "45 55");
  ExpectLines(kSrc, "ending ", "45 55");
  ExpectLines(kSrc, "inner ", "35");
}

TEST(SequenceActualBinding, AnOmittedActualBesideAClockedOneTakesItsDefault) {
  const std::string kSrc = InstanceBench(
      "",
      "sequence os(x = a, sequence y);\n"
      "    @(posedge clk) x ##1 y;\n"
      "  endsequence\n"
      "  sequence ot(x = a, y = b, sequence z);\n"
      "    @(posedge clk) x ##1 y ##1 z;\n"
      "  endsequence\n  " +
          CoveredAlone("clocked", "os(, @(posedge clk) b)") + "\n  " +
          CoveredAlone("chain", "os(, b ##1 a)") + "\n  " +
          CoveredAlone("both", "ot(, , @(posedge clk) b)") + "\n  " +
          CoveredAlone("named", "os(.x(), .y(@(posedge clk) b))") + "\n  " +
          CoveredAlone("ending", "os(.y(@(posedge clk) b), .x())"));
  ExpectLines(kSrc, "clocked ", "25 35 45");
  ExpectLines(kSrc, "chain ", "35");
  ExpectLines(kSrc, "both ", "35 45 55");
  ExpectLines(kSrc, "named ", "25 35 45");
  ExpectLines(kSrc, "ending ", "25 35 45");
}

const char kClockedPair[] =
    "sequence os(x = a, sequence y);\n"
    "    @(posedge clk) x ##1 y;\n"
    "  endsequence\n  ";

TEST(SequenceActualBinding, AClockedOrGroupedActualIsReadInsideAChain) {
  const std::string kSrc = InstanceBench(
      "", std::string(kClockedPair) +
              Covered("omitted", "!b ##1 os(, @(posedge clk) b)") + "\n  " +
              Covered("given", "!b ##1 os(b, @(posedge clk) b)") + "\n  " +
              Covered("grouped", "!b ##1 os(, (b ##1 a))"));
  ExpectLines(kSrc, "omitted ", "25 35");
  ExpectLines(kSrc, "given ", "35");
  ExpectLines(kSrc, "grouped ", "35");
}

TEST(SequenceActualBinding, AnActualOnAnotherClockIsReadAtThatClocksTicks) {
  const std::string kSrc = InstanceBench(
      "", std::string(kClockedPair) +
              CoveredAlone("alone", "os(, @(negedge clk) b)") + "\n  " +
              Covered("chained", "!b ##1 os(, @(negedge clk) b)") + "\n  " +
              Covered("inner", "!b ##1 os(, b ##1 @(negedge clk) a)"));
  ExpectLines(kSrc, "alone ", "30 40");
  ExpectLines(kSrc, "chained ", "30");
  ExpectLines(kSrc, "inner ", "30 40");
}

TEST(SequenceActualBinding, DISABLED_AnInstanceWithNoListTakesEveryDefault) {
  ExpectLines(InstanceBench("", kDefaulted + Covered("all", "sa")), "all ",
              "35");
}

constexpr const char* kNamesakes =
    "package k; logic f = 1; endpackage\n"
    "package f; logic y = 1; endpackage\n"
    "package kc; class f; static logic v = 1; endclass endpackage\n"
    "logic f = 1;\n";

TEST(FormalSubstitution, LeavesAMemberOfTheFormalsNameInASequence) {
  const std::string kSrc = InstanceBench(
      kNamesakes,
      "struct { logic f, g; } s = '{1, 0};\n"
      "  sequence member(f); s.f ##0 !f; endsequence\n"
      "  sequence packaged(f); k::f ##0 !f; endsequence\n"
      "  sequence package_of_its_name(f); f::y ##0 !f; endsequence\n"
      "  sequence unit(f); $unit::f ##0 !f; endsequence\n"
      "  sequence class_of_its_name(f); kc::f::v ##0 !f; endsequence\n  " +
          Covered("member", "member(b)") + "\n  " +
          Covered("packaged", "packaged(b)") + "\n  " +
          Covered("prefix", "package_of_its_name(b)") + "\n  " +
          Covered("unit", "unit(b)") + "\n  " +
          Covered("class", "class_of_its_name(b)"));
  ExpectLines(kSrc, "member ", "5 15");
  ExpectLines(kSrc, "packaged ", "5 15");
  ExpectLines(kSrc, "prefix ", "5 15");
  ExpectLines(kSrc, "unit ", "5 15");
  ExpectLines(kSrc, "class ", "5 15");
}

TEST(FormalSubstitution, LeavesAMemberOfTheFormalsNameInAPropertyAndAChecker) {
  const std::string kSrc =
      InstanceBench("",
                    "struct { logic f, g; } s = '{1, 0};\n"
                    "  property held(f); s.f && !f; endproperty\n"
                    "  checker watched(f, logic c);\n"
                    "    cover property (@(posedge c) s.f && !f)\n"
                    "      $display(\"checker %0t\", $time);\n"
                    "  endchecker\n"
                    "  watched w(b, clk);\n  " +
                        Covered("property", "held(b)"));
  ExpectLines(kSrc, "property ", "5 15");
  ExpectLines(kSrc, "checker ", "5 15");
}

TEST(SequenceInstanceUse, AnAssertionOfACycleIsReportedAndDecidesNothing) {
  const std::string kSrc =
      InstanceBench("",
                    "sequence s1; a ##1 s2; endsequence\n"
                    "  sequence s2; a ##1 s1; endsequence\n"
                    "  sequence pair; a ##1 a; endsequence\n"
                    "  assert property (@(posedge clk) a ##1 s1)\n"
                    "    $display(\"cycle %0t\", $time);\n"
                    "  else $display(\"cycle %0t\", $time);\n  " +
                        Covered("pair", "a ##1 pair"));
  SimFixture f;
  const std::string kOut = RunCapture(kSrc, f);
  for (const std::string kName : {"s1", "s2"}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        std::format("cyclic dependency among named sequences involving \"{}\"",
                    kName),
        LineHolding(kSrc, "sequence " + kName + ";"), "16.8"))
        << kName;
  }
  EXPECT_EQ(LinesStartingWith(kOut, "cycle "), "") << kOut;
  EXPECT_EQ(LinesStartingWith(kOut, "pair "), "25 35") << kOut;
}

TEST(FormalSubstitution, ReplacesTheFormalAMemberIsSelectedFrom) {
  const std::string kSrc =
      InstanceBench("",
                    "struct { logic f, g; } s = '{1, 0};\n"
                    "  logic [1:0] v = 2'b10;\n"
                    "  sequence of_formal(g); g.f ##0 !b; endsequence\n"
                    "  sequence indexed(g); v[g] ##0 !b; endsequence\n  " +
                        Covered("selected", "of_formal(s)") + "\n  " +
                        Covered("indexed", "indexed(1)"));
  ExpectLines(kSrc, "selected ", "5 15");
  ExpectLines(kSrc, "indexed ", "5 15");
}

}  // namespace
