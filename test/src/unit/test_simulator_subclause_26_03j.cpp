#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

std::string RunClean(const std::string& design) {
  SimFixture f;
  std::string out = RunCapture(design, f);
  EXPECT_FALSE(f.has_errors) << design;
  return out;
}

struct UseAboveABlocksOwn {
  std::string_view outer;
  std::string_view drive;
  std::string_view use;
  std::string_view inner;
  std::string_view shown;
};

constexpr std::string_view kChildren =
    "module reads(input var int v);\n"
    "  initial #1 $display(\"%0d\", v);\n"
    "endmodule\n"
    "module writes(output int v);\n"
    "  assign v = 4;\n"
    "endmodule\n"
    "module drives(output [3:0] v);\n"
    "  assign v = 4;\n"
    "endmodule\n"
    "module joins(inout [3:0] v);\n"
    "  initial #1 $display(\"%0d\", v);\n"
    "endmodule\n"
    "module second(input var int a, input var int b);\n"
    "  initial #1 $display(\"%0d\", b);\n"
    "endmodule\n"
    "module holds #(parameter int P = 0);\n"
    "  initial $display(\"%0d\", P);\n"
    "endmodule\n"
    "module drives_bit(output logic v);\n"
    "  assign v = 1;\n"
    "endmodule\n";

std::string BlockUsing(const UseAboveABlocksOwn& c) {
  return std::format("  if (1) begin : g\n    {}\n    {}\n  end\n", c.use,
                     c.inner);
}

void ExpectTheEnclosingModules(const UseAboveABlocksOwn& c) {
  EXPECT_EQ(RunClean(std::format("{}module top;\n  {}\n  {}\n{}endmodule\n",
                                 kChildren, c.outer, c.drive, BlockUsing(c))),
            c.shown);
}

void ExpectTheOneFoundOutside(const UseAboveABlocksOwn& c) {
  ExpectTheEnclosingModules(c);
  EXPECT_EQ(
      RunClean(std::format("{}package pk;\n  {}\nendpackage\n"
                           "module top;\n  import pk::*;\n  {}\n{}endmodule\n",
                           kChildren, c.outer, c.drive, BlockUsing(c))),
      c.shown);
  EXPECT_EQ(RunClean(std::format("{}{}\nmodule top;\n  {}\n{}endmodule\n",
                                 kChildren, c.outer, c.drive, BlockUsing(c))),
            c.shown);
}

TEST(NameBoundWhereverItStands, InAnEventControl) {
  for (const UseAboveABlocksOwn& c :
       {UseAboveABlocksOwn{
            .outer = "logic x = 0;",
            .drive = "initial #2 x = 1;",
            .use = "initial @(posedge x) $display(\"%0t\", $time);",
            .inner = "logic x = 0; initial #1 x = 1;",
            .shown = "2\n"},
        UseAboveABlocksOwn{
            .outer = "logic x = 0;",
            .drive = "initial #2 x = 1;",
            .use = "logic c = 0; initial @(x or c) $display(\"%0t\", $time);",
            .inner = "logic x = 0; initial #1 x = 1;",
            .shown = "2\n"},
        UseAboveABlocksOwn{.outer = "event x;",
                           .drive = "initial #2 -> x;",
                           .use = "initial @(x) $display(\"%0t\", $time);",
                           .inner = "event x; initial #1 -> x;",
                           .shown = "2\n"},
        UseAboveABlocksOwn{
            .outer = "logic x = 0;",
            .drive = "initial #2 x = 1;",
            .use = "logic [3:0] z = 0; always_ff @(posedge x) z <= 3; "
                   "initial begin #1 $write(\"%0d \", z); #2 "
                   "$display(\"%0d\", z); end",
            .inner = "logic x = 0; initial #0 x = 1;",
            .shown = "0 3\n"}}) {
    ExpectTheOneFoundOutside(c);
  }
}

TEST(NameBoundWhereverItStands, InAPortConnection) {
  for (std::string_view connection :
       {"reads u(x);", "reads u(.v(x));", "reads u(x + 0);",
        "second u(.a(), .b(x));"}) {
    ExpectTheOneFoundOutside({.outer = "int x = 1;",
                              .drive = "",
                              .use = connection,
                              .inner = "int x = 8;",
                              .shown = "1\n"});
  }
  ExpectTheOneFoundOutside(
      {.outer = "int x;",
       .drive = "initial #2 $display(\"%0d\", x);",
       .use = "writes u(x); initial #1 $display(\"%0d\", x);",
       .inner = "int x;",
       .shown = "4\n4\n"});
  ExpectTheEnclosingModules(
      {.outer = "wire [7:0] x;",
       .drive = "",
       .use = "drives u(x[3:0]); initial #1 $display(\"%b\", x);",
       .inner = "wire [7:0] x;",
       .shown = "zzzz0100\n"});
  ExpectTheEnclosingModules({.outer = "wire [3:0] x;",
                             .drive = "assign x = 4'd6;",
                             .use = "joins u(x);",
                             .inner = "wire [3:0] x;",
                             .shown = "6\n"});
}

TEST(NameBoundWhereverItStands, AtAGatesTerminals) {
  ExpectTheOneFoundOutside(
      {.outer = "logic [1:0] x = 2'b01;",
       .drive = "",
       .use = "wire z; and (z, x[0], 1'b1); initial #1 $display(\"%b\", z);",
       .inner = "logic [1:0] x = 2'b00;",
       .shown = "1\n"});
  ExpectTheEnclosingModules(
      {.outer = "wire [1:0] x;",
       .drive = "",
       .use = "buf (x[0], 1'b1); initial #1 $display(\"%b\", x);",
       .inner = "wire [1:0] x;",
       .shown = "z1\n"});
}

TEST(NameBoundWhereverItStands, InAConcurrentAssertion) {
  constexpr std::string_view kClock = "logic c = 0; initial #1 c = 1; ";
  constexpr std::string_view kActions =
      " $display(\"ok\"); else $display(\"no\");";
  for (std::string_view assertion :
       {"a: assert property (@(posedge c) x == 2)",
        "sequence s; x == 2; endsequence a: assert property (@(posedge c) s)",
        "property p; @(posedge c) x == 2; endproperty a: assert property "
        "(p)"}) {
    ExpectTheOneFoundOutside(
        {.outer = "logic [3:0] x = 2;",
         .drive = "",
         .use = std::format("{}{}{}", kClock, assertion, kActions),
         .inner = "logic [3:0] x = 8;",
         .shown = "ok\n"});
  }
  ExpectTheOneFoundOutside(
      {.outer = "logic x = 0;",
       .drive = "initial #2 x = 1;",
       .use = "a: assert property (@(posedge x) 1) $display(\"%0t\", $time);",
       .inner = "logic x = 0; initial #1 x = 1;",
       .shown = "2\n"});
}

TEST(NameBoundWhereverItStands, InACoverpointOrAScopeRandomize) {
  ExpectTheOneFoundOutside(
      {.outer = "int x = 2;",
       .drive = "",
       .use = "covergroup cg; coverpoint x { bins b = {2}; } endgroup "
              "cg h = new; initial begin #1 h.sample(); "
              "$display(\"%0.1f\", h.get_coverage()); end",
       .inner = "int x = 8;",
       .shown = "100.0\n"});
  ExpectTheOneFoundOutside(
      {.outer = "int x = 1;",
       .drive = "",
       .use = "initial #1 begin void'(std::randomize(x) with {x == 5;}); "
              "$display(\"%0d\", x); end",
       .inner = "int x = 8;",
       .shown = "5\n"});
}

TEST(NameBoundWhereverItStands, AnUndeclaredNetAboveAnImportIsImplicit) {
  for (std::string_view use :
       {"drives_bit u(x);", "buf (x, 1'b1);", "assign x = 1'b1;",
        "wire w; assign w = 1'b1; alias w = x;"}) {
    EXPECT_EQ(RunClean(std::format(
                  "{}package pk;\n  int x = 8;\nendpackage\n"
                  "module top;\n  {}\n  import pk::*;\n"
                  "  initial #1 $display(\"%b %0d\", x, pk::x);\nendmodule\n",
                  kChildren, use)),
              "1 8\n");
  }
}

constexpr std::string_view kPackageSubroutines =
    "package pk;\n"
    "  function int f(); return 1; endfunction\n"
    "  task t(); $display(\"1\"); endtask\n"
    "  function void v(); $display(\"1\"); endfunction\n"
    "endpackage\n";

constexpr std::string_view kOwnF = "function int f(); return 2; endfunction";

TEST(CallBoundToItsScopesOwnSubroutine, AboveTheDeclarationInAModule) {
  struct Call {
    std::string_view use;
    std::string_view own;
  };
  for (const Call& call :
       {Call{.use = "initial $display(\"%0d\", f());", .own = kOwnF},
        Call{.use = "wire [3:0] w; assign w = f(); "
                    "initial #1 $display(\"%0d\", w);",
             .own = kOwnF},
        Call{.use = "reads u(f());", .own = kOwnF},
        Call{.use = "if (1) begin : g initial $display(\"%0d\", f()); end",
             .own = kOwnF},
        Call{.use = "initial t();",
             .own = "task t(); $display(\"2\"); endtask"},
        Call{.use = "initial t;", .own = "task t(); $display(\"2\"); endtask"},
        Call{.use = "initial v;",
             .own = "function void v(); $display(\"2\"); endfunction"},
        Call{.use = "initial v();",
             .own = "function void v(); $display(\"2\"); endfunction"}}) {
    EXPECT_EQ(RunClean(std::format(
                  "{}{}module top;\n  import pk::*;\n  {}\n  {}\n"
                  "endmodule\n",
                  kChildren, kPackageSubroutines, call.use, call.own)),
              "2\n");
  }
}

TEST(CallBoundToItsScopesOwnSubroutine, AboveTheDeclarationInAGenerateBlock) {
  EXPECT_EQ(RunClean(std::format("{}module top;\n  import pk::*;\n"
                                 "  if (1) begin : g\n"
                                 "    initial $display(\"%0d\", f());\n"
                                 "    {}\n  end\nendmodule\n",
                                 kPackageSubroutines, kOwnF)),
            "2\n");
}

TEST(CallBoundToItsScopesOwnSubroutine, ElseToTheOneImportedAboveIt) {
  EXPECT_EQ(RunClean(std::format("{}module top;\n  import pk::*;\n"
                                 "  initial $display(\"%0d\", f());\n"
                                 "  if (1) begin : g\n    {}\n  end\n"
                                 "endmodule\n",
                                 kPackageSubroutines, kOwnF)),
            "1\n");
}

TEST(NameBoundWhereverItStands, InARandomizeOfTheScopeOrOfAnElement) {
  ExpectTheOneFoundOutside(
      {.outer = "int x = 1;",
       .drive = "",
       .use = "initial #1 begin void'(randomize(x) with {x == 5;}); "
              "$display(\"%0d\", x); end",
       .inner = "int x = 8;",
       .shown = "5\n"});
  EXPECT_EQ(RunClean("class K; rand int p; endclass\n"
                     "module top;\n"
                     "  K k[1];\n"
                     "  initial begin\n"
                     "    k[0] = new;\n"
                     "    void'(k[0].randomize() with { p == 5; });\n"
                     "    $display(\"%0d\", k[0].p);\n"
                     "  end\n"
                     "endmodule\n"),
            "5\n");
}

TEST(NameBoundWhereverItStands, AQualifiedNameInAPortConnectionIsTheOneNamed) {
  constexpr std::string_view kTop =
      "module top;\n  if (1) begin : g\n    reads u({}::x);\n"
      "    int x = 8;\n  end\nendmodule\n";
  EXPECT_EQ(RunClean(std::format("{}package pk;\n  int x = 1;\nendpackage\n{}",
                                 kChildren, std::format(kTop, "pk"))),
            "1\n");
  EXPECT_EQ(RunClean(std::format("{}int x = 2;\n{}", kChildren,
                                 std::format(kTop, "$unit"))),
            "2\n");
}

TEST(NameBoundWhereverItStands, AsTheTypeOfACastOrASizeQuery) {
  ExpectTheOneFoundOutside({.outer = "typedef logic [2:0] T;",
                            .drive = "",
                            .use = "initial #1 $display(\"%0d\", T'(15));",
                            .inner = "int T = 8;",
                            .shown = "7\n"});
  ExpectTheOneFoundOutside({.outer = "typedef logic [2:0] T;",
                            .drive = "",
                            .use = "initial #1 $display(\"%0d\", $bits(T));",
                            .inner = "typedef int T;",
                            .shown = "3\n"});
}

}  // namespace
