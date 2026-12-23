#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <string>

#include "fixture_sdf_files.h"
#include "fixture_sdf_interconnect.h"
#include "fixture_vpi_run.h"
#include "helpers_reported_error.h"
#include "simulator/specify_sdf.h"

using namespace delta;

namespace {

const char* const kCells =
    "module drv(output wire q);\n"
    "  reg r;\n"
    "  assign q = r;\n"
    "endmodule\n"
    "module ld(input wire d);\n"
    "endmodule\n"
    "module mid(input wire d);\n"
    "  ld m1(.d(d));\n"
    "endmodule\n"
    "module tap(output wire q);\n"
    "  drv k(.q(q));\n"
    "  ld m(.d(q));\n"
    "endmodule\n";

std::string Board(const std::string& items) {
  return std::string(kCells) + "module top;\n" + items + "endmodule\n";
}

constexpr uint64_t kNone = ~0ull;

struct RiseWanted {
  const char* source;
  const char* load;
  uint64_t rise;
};

void ExpectAfter(const std::string& items, const std::string& entries,
                 std::size_t warnings,
                 std::initializer_list<RiseWanted> wanted) {
  SCOPED_TRACE(entries);
  SdfInterconnectDesign d;
  ASSERT_TRUE(d.Build(Board(items)));
  EXPECT_EQ(d.Annotate(SdfDelay(entries)).warnings.size(), warnings);
  for (const RiseWanted& want : wanted) {
    const InterconnectDelay* got = d.Load(want.source, want.load);
    EXPECT_EQ(got == nullptr ? kNone : got->delays[0], want.rise)
        << want.source << " -> " << want.load;
  }
}

const char* const kGateBesideALoad =
    "  wire n, o1, o2;\n"
    "  drv u1(.q(n));\n"
    "  ld u22(.d(n));\n"
    "  and u2(o1, n, n);\n"
    "  and a_gate_of_long_name(o2, n, n);\n";

TEST(SdfInterconnectEnds, APortSharingAPrefixWithAGateIsAnnotated) {
  ExpectAfter(kGateBesideALoad, "(INTERCONNECT u1/q u22/d (4))", 0,
              {{"u1/q", "u22/d", 4}});
}

TEST(SdfInterconnectEnds, AGateNamedByItselfIsWarnedAbout) {
  for (const char* entry :
       {"(INTERCONNECT u1/q u2 (4))", "(PORT u2 (4))", "(NETDELAY u2 (4))"}) {
    ExpectAfter(kGateBesideALoad, entry, 1,
                {{"u1/q", "u2", kNone}, {"u1/q", "u22/d", kNone}});
  }
}

const char* const kDriverAndNestedLoad =
    "  wire n;\n"
    "  drv u1(.q(n));\n"
    "  mid u2(.d(n));\n";

TEST(SdfInterconnectEnds, AnInterconnectLoadIsNoInstanceAndNoNet) {
  for (const char* entry :
       {"(INTERCONNECT u1/q u2 (3))", "(INTERCONNECT u1/q n (3))"}) {
    ExpectAfter(kDriverAndNestedLoad, entry, 1,
                {{"u1/q", "u2/d", kNone}, {"u1/q", "u2/m1/d", kNone}});
  }
  for (const char* entry :
       {"(INTERCONNECT u1/q u2/d (3))", "(NETDELAY n (3))"}) {
    ExpectAfter(kDriverAndNestedLoad, entry, 0,
                {{"u1/q", "u2/d", 3}, {"u1/q", "u2/m1/d", 3}});
  }
}

TEST(SdfInterconnectEnds, AnOutputPortIsNoLoadThoughItFeedsOneInside) {
  const char* const kItems =
      "  wire n;\n"
      "  drv u1(.q(n));\n"
      "  tap u2(.q(n));\n";
  ExpectAfter(kItems, "(INTERCONNECT u1/q u2/q (3))", 1,
              {{"u1/q", "u2/q", kNone}, {"u1/q", "u2/m/d", kNone}});
  ExpectAfter(kItems, "(INTERCONNECT u1/q u2/m/d (3))", 0,
              {{"u1/q", "u2/m/d", 3}});
}

TEST(SdfInterconnectEnds, ANetdelayOnANetWithNoLoadIsWarnedAbout) {
  ExpectAfter(
      "  wire lone, n;\n"
      "  drv u1(.q(lone));\n"
      "  drv u3(.q(n));\n"
      "  ld u2(.d(n));\n",
      "(NETDELAY lone (3))", 1, {{"u3/q", "u2/d", kNone}});
}

TEST(SdfInterconnectEnds, InstancesSharingAPrefixAreAnnotatedApart) {
  const char* const kItems =
      "  wire n;\n"
      "  drv u1(.q(n));\n"
      "  drv u12(.q(n));\n"
      "  mid u2(.d(n));\n"
      "  mid u22(.d(n));\n";
  ExpectAfter(kItems, "(INTERCONNECT u1/q u2/d (5))", 0,
              {{"u1/q", "u2/d", 5},
               {"u1/q", "u2/m1/d", 5},
               {"u12/q", "u2/d", kNone},
               {"u1/q", "u22/d", kNone},
               {"u1/q", "u22/m1/d", kNone}});
  ExpectAfter(kItems, "(INTERCONNECT u12/q u22/d (6))", 0,
              {{"u12/q", "u22/d", 6},
               {"u12/q", "u22/m1/d", 6},
               {"u1/q", "u22/d", kNone},
               {"u12/q", "u2/d", kNone}});
}

TEST(SdfInterconnectEnds, ADelayIsFromTheNetOfItsLoadAndNoOther) {
  ExpectAfter(
      "  wire na, nb;\n"
      "  drv u1(.q(na));\n"
      "  drv u3(.q(nb));\n"
      "  ld u2(.d(nb));\n",
      "(INTERCONNECT u3/q u2/d (4))", 0,
      {{"u3/q", "u2/d", 4},
       {"nb", "u2/d", 4},
       {"na", "u2/d", kNone},
       {"u1/q", "u2/d", kNone}});
}

TEST(SdfInterconnectEnds, ADesignWithNoInstanceWarnsOfEveryEntry) {
  for (const char* items : {"", "  wire b;\n"}) {
    SCOPED_TRACE(items);
    ExpectAfter(items, "(INTERCONNECT a b (3)) (PORT b (3)) (NETDELAY b (3))",
                3, {{"a", "b", kNone}});
  }
}

struct TransitionWanted {
  uint64_t delay;
  uint64_t reject;
  uint64_t error;
};

void ExpectTransition(const std::string& entries, std::size_t transition,
                      const TransitionWanted& want) {
  SCOPED_TRACE(entries);
  SdfInterconnectDesign d;
  ASSERT_TRUE(d.Build(Board(kDriverAndNestedLoad)));
  EXPECT_TRUE(d.Annotate(SdfDelay(entries)).warnings.empty());
  const InterconnectDelay* got = d.Load("u1/q", "u2/d");
  ASSERT_NE(got, nullptr);
  EXPECT_EQ(got->delays[transition], want.delay);
  EXPECT_EQ(got->reject_limit[transition], want.reject);
  EXPECT_EQ(got->error_limit[transition], want.error);
}

TEST(SdfInterconnectHeldValue, AnEmptyDelayWithNoneInForceStaysZero) {
  const char* const kEntry = "(INTERCONNECT u1/q u2/d () (7))";
  ExpectTransition(kEntry, 0, {.delay = 0, .reject = 0, .error = 0});
  ExpectTransition(kEntry, 1, {.delay = 7, .reject = 7, .error = 7});
}

TEST(SdfInterconnectHeldValue, AnEmptyLimitWithNoneInForceStaysZero) {
  ExpectTransition("(PORT u2/d ((10) () ()))", 0,
                   {.delay = 10, .reject = 0, .error = 0});
  ExpectTransition("(PORT u2/d ((10) () (6)))", 0,
                   {.delay = 10, .reject = 0, .error = 6});
  ExpectTransition("(INTERCONNECT u1/q u2/d ((10) (0) ()))", 0,
                   {.delay = 10, .reject = 0, .error = 0});
}

TEST(SdfInterconnectHeldValue, AnEmptyLimitHoldsTheOneInForce) {
  const std::string kFirst = "(PORT u2/d ((10) (4) (6))) ";
  ExpectTransition(kFirst + "(PORT u2/d ((5) (2) ()))", 0,
                   {.delay = 5, .reject = 2, .error = 6});
  ExpectTransition(kFirst + "(NETDELAY n ((12) () ()))", 0,
                   {.delay = 12, .reject = 4, .error = 6});
  ExpectTransition(kFirst + "(PORT u2/d (12))", 0,
                   {.delay = 12, .reject = 12, .error = 12});
}

class SdfInterconnectOfARun : public VpiDesignRun {};

TEST_F(SdfInterconnectOfARun, ASourceThatIsNoPortOnTheNetIsWarnedAbout) {
  SdfFilesInMemory files;
  files.texts["gone.sdf"] =
      "(DELAYFILE (CELL (CELLTYPE \"top\") (INSTANCE top) (DELAY (ABSOLUTE "
      "(INTERCONNECT lone u2/i (3)) (INTERCONNECT u1/nosuch u2/i (3)) "
      "(INTERCONNECT v1/o u2/i (3))))))";
  files.ServeTo(f_.ctx);
  Run("module drv(output o); assign o = 1'b1; endmodule\n"
      "module bus(output [1:0] o); assign o = 2'b01; endmodule\n"
      "module rcv(input i); endmodule\n"
      "module top; wire w; wire [1:0] x; drv u1(w); rcv u2(w); bus v1(x);\n"
      "  initial #1 $sdf_annotate(\"gone.sdf\");\n"
      "endmodule\n");
  for (const char* reason : {"lone not found", "u1/nosuch not found",
                             "v1/o is not on the same net as u2/i"}) {
    EXPECT_TRUE(
        ReportedWarning(f_.diag.Diagnostics(),
                        std::string("SDF annotator: INTERCONNECT source ") +
                            reason + "; delay annotated to u2/i anyway",
                        5, "32.9"));
  }
}

}  // namespace
