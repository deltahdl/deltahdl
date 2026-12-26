#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

constexpr std::string_view kTypedef = "typedef type(logic [6:0]) t;";

std::string Placed(std::string_view before, std::string_view after) {
  return std::string(before).append(kTypedef).append(after);
}

struct TypedefPlace {
  std::string source;
  std::string_view printed;
};

TEST(TypedefOfADataTypeReferenceSim, TakesTheDataTypeInEachPlace) {
  const TypedefPlace kPlaces[] = {
      {Placed("module m;\n  ",
              "\n  t x;\n  initial $display(\"%0d\", $bits(x));\n"
              "endmodule\n"),
       "7\n"},
      {Placed("",
              "\nmodule m;\n  t x;\n  initial $display(\"%0d\", $bits(x));\n"
              "endmodule\n"),
       "7\n"},
      {Placed("package pk;\n  ",
              "\n  t pv;\nendpackage\nmodule m;\n  pk::t x;\n"
              "  initial $display(\"%0d %0d\", $bits(x), $bits(pk::pv));\n"
              "endmodule\n"),
       "7 7\n"},
      {Placed("interface ifc;\n  ",
              "\n  t x;\nendinterface\nmodule m;\n  ifc i();\n"
              "  initial $display(\"%0d\", $bits(i.x));\nendmodule\n"),
       "7\n"},
      {Placed("program pg;\n  ",
              "\n  t x;\n  initial $display(\"%0d\", $bits(x));\n"
              "endprogram\nmodule m;\n  pg p();\nendmodule\n"),
       "7\n"},
      {Placed("module m;\n  if (1) begin : g\n    ",
              "\n    t x;\n    initial $display(\"%0d\", $bits(x));\n"
              "  end\nendmodule\n"),
       "7\n"},
      {Placed("class C;\n  ",
              "\n  t x;\nendclass\nmodule m;\n  C c = new;\n  C::t y;\n"
              "  initial $display(\"%0d %0d\", $bits(c.x), $bits(y));\n"
              "endmodule\n"),
       "7 7\n"},
      {Placed("module m;\n  task automatic tk;\n    ",
              "\n    t x;\n    $display(\"%0d\", $bits(x));\n  endtask\n"
              "  initial tk;\nendmodule\n"),
       "7\n"},
      {Placed("module m;\n  function automatic void fn;\n    ",
              "\n    t x;\n    $display(\"%0d\", $bits(x));\n  endfunction\n"
              "  initial fn;\nendmodule\n"),
       "7\n"},
      {Placed("module m;\n  initial begin\n    ",
              "\n    t x;\n    $display(\"%0d\", $bits(x));\n  end\n"
              "endmodule\n"),
       "7\n"},
  };
  for (const TypedefPlace& place : kPlaces) {
    SCOPED_TRACE(place.source);
    SimFixture f;
    EXPECT_EQ(RunCapture(place.source, f), place.printed);
  }
}

TEST(TypedefOfADataTypeReferenceSim, TakesEachKindOfDataType) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package pk; typedef logic [2:0] pt; endpackage\n"
                 "class C; int v = 11; endclass\n"
                 "typedef logic [5:0] base_t;\n"
                 "module m;\n"
                 "  typedef type(real) kt;\n"
                 "  typedef type(byte) at;\n"
                 "  typedef type(bit signed [3:0]) st;\n"
                 "  typedef type(struct packed { logic [2:0] a; logic [1:0] b; "
                 "}) gt;\n"
                 "  typedef type(base_t) nt;\n"
                 "  typedef type(pk::pt) qt;\n"
                 "  typedef type(C) ct;\n"
                 "  kt k;\n"
                 "  at a;\n"
                 "  st s = -1;\n"
                 "  gt p;\n"
                 "  nt n;\n"
                 "  qt q;\n"
                 "  ct c;\n"
                 "  initial begin\n"
                 "    c = new;\n"
                 "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", $bits(k), "
                 "$bits(a),\n"
                 "             $bits(s), s, $bits(p), $bits(n), $bits(q));\n"
                 "    $display(\"%0d\", c.v);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "64 8 4 -1 5 6 3\n11\n");
}

struct ReferencedStructure {
  std::string_view ahead;
  std::string_view inside;
  std::string_view reference;
};

constexpr std::string_view kStructure =
    "struct { int k; struct { logic [6:0] a; int b; } v; } w;\n";

constexpr ReferencedStructure kModuleReferences[] = {
    {"", kStructure, "var type(w) r;\n"},
    {"", kStructure, "typedef type(w) t;\nt r;\n"},
    {"", kStructure, "initial begin\nvar type(w) r;\n"},
    {"", "",
     "initial begin\n  struct { int k; struct { logic [6:0] a; int b; "
     "} v; } w;\n  var type(w) r;\n"},
    {kStructure, "", "var type(w) r;\n"},
    {"package p;\n"
     "struct { int k; struct { logic [6:0] a; int b; } v; } w;\n"
     "endpackage\n",
     "", "var type(p::w) r;\n"},
    {"package p;\ntypedef logic [6:0] a_t;\n"
     "typedef struct { a_t a; int b; } in_t;\n"
     "struct { int k; in_t v; } w;\nendpackage\n",
     "", "var type(p::w) r;\n"},
    {"package p;\ntypedef logic [6:0] a_t;\n"
     "typedef struct { a_t a; int b; } in_t;\n"
     "struct { int k; in_t v; } w;\nendpackage\n",
     "import p::w;\ntypedef byte a_t;\n", "var type(w) r;\n"},
};

TEST(StructureTypeReferenceSim, HoldsEachMemberAtItsOwnWidth) {
  for (const ReferencedStructure& from : kModuleReferences) {
    const bool kOpensABlock = from.reference.starts_with("initial begin");
    const std::string kSource =
        std::string(from.ahead)
            .append("module m;\n")
            .append(from.inside)
            .append(from.reference)
            .append(kOpensABlock ? "" : "initial begin\n")
            .append(
                "  r.k = 5;\n  r.v.a = 200;\n  r.v.b = -3;\n"
                "  $display(\"%0d %0d %0d %0d %0d\", r.k, r.v.a, r.v.b,\n"
                "           $bits(r), $bits(r.v.a));\n"
                "end\nendmodule\n");
    SCOPED_TRACE(kSource);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), "5 72 -3 71 7\n");
  }
}

TEST(StructureTypeReferenceSim, TakesTheMembersDefaultsUnlessInitialized) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  struct { int a = 5; int b; } w;\n"
                       "  var type(w) r;\n"
                       "  var type(w) s = '{1, 2};\n"
                       "  initial $display(\"%0d %0d %0d %0d\", r.a, r.b, s.a, "
                       "s.b);\n"
                       "endmodule\n",
                       f),
            "5 0 1 2\n");
}

TEST(StructureTypeReferenceSim, AUnionsMembersShareItsStorage) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  union packed { int i; logic [31:0] u; } w;\n"
                       "  var type(w) r;\n"
                       "  initial begin\n"
                       "    r.i = -2;\n"
                       "    $display(\"%h %0d\", r.u, $bits(r));\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "fffffffe 32\n");
}

TEST(StructureTypeReferenceSim, MatchesTheStructureItNamesAndNoOther) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  typedef int in_t;\n"
                       "  struct { in_t a; } pw;\n"
                       "endpackage\n"
                       "module m;\n"
                       "  struct { int a; } w;\n"
                       "  struct { int a; } o;\n"
                       "  var type(w) r;\n"
                       "  var type(p::pw) pr;\n"
                       "  localparam bit S = type(r) == type(w);\n"
                       "  localparam bit O = type(r) == type(o);\n"
                       "  localparam bit P = type(pr) == type(p::pw);\n"
                       "  localparam bit Q = type(pr) == type(w);\n"
                       "  initial $display(\"%0d %0d %0d %0d\", S, O, P, Q);\n"
                       "endmodule\n",
                       f),
            "1 0 1 0\n");
}

TEST(StructureTypeReferenceSim, ATypeParameterTakesAStructureWrittenInPlace) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  localparam type T = type(struct packed {\n"
                       "    enum bit { A, B } e; logic [1:0] k; });\n"
                       "endpackage\n"
                       "module m;\n"
                       "  p::T v;\n"
                       "  initial $display(\"%0d\", $bits(v));\n"
                       "endmodule\n",
                       f),
            "3\n");
}

TEST(StructureTypeReferenceSim, AValueOfAPackagesTypedefKeepsItsWidth) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  typedef logic [8:0] t;\n"
                       "  t v;\n"
                       "endpackage\n"
                       "typedef logic [4:0] u;\n"
                       "u g;\n"
                       "module m;\n"
                       "  typedef byte t;\n"
                       "  typedef byte u;\n"
                       "  var type(p::v) a;\n"
                       "  var type(g) b;\n"
                       "  initial $display(\"%0d %0d\", $bits(a), $bits(b));\n"
                       "endmodule\n",
                       f),
            "9 5\n");
}

}  // namespace
