#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

constexpr std::string_view kPackedPropertyStructure =
    "struct packed { logic [3:0] a; bit b; }";

std::string PackedPropertyClass(std::string_view name, std::string_view type,
                                std::string_view own = "") {
  const std::string kType(type);
  return "class " + std::string(name) + ";\n" + std::string(own) + "  " +
         kType + " c;\n  " + kType + " d = 20;\n  " + kType + " e;\n" +
         "  static " + kType + " s;\n  " + kType + " ca[2];\n" +
         "  function void set(); e = 0; e.a = 26; endfunction\n"
         "endclass\n";
}

std::string PackedPropertyChecks(std::string_view handle,
                                 std::string_view cls) {
  const std::string kH(handle);
  const std::string kS(cls);
  return "    " + kH + ".c = 0; " + kH + ".c.a = 26;\n" +
         "    $write(\"%0d %0d \", " + kH + ".c.a, " + kH + ".c);\n" + "    " +
         kH + ".c = 20;\n" + "    $write(\"%0d %0d \", " + kH + ".c.a, " + kH +
         ".c.b);\n" + "    " + kH + ".c.b = 3; " + kH + ".c.a = 9;\n" +
         "    $write(\"%0d %0d %0d \", " + kH + ".c.b, " + kH + ".c.a, " + kH +
         ".c);\n" + "    " + kH + ".set();\n" + "    $write(\"%0d %0d \", " +
         kH + ".e, " + kH + ".d.a);\n" + "    " + kS + "::s = 0; " + kS +
         "::s.a = 26; " + kH + ".ca[1] = 0; " + kH + ".ca[1].a = 26;\n" +
         "    $display(\"%0d %0d\", " + kS + "::s, " + kH + ".ca[1]);\n";
}

constexpr std::string_view kPackedPropertyLine =
    "10 20 10 0 1 9 19 20 10 20 20\n";

std::string Repeated(std::string_view line, int times) {
  std::string out;
  for (int i = 0; i < times; ++i) out += line;
  return out;
}

TEST(PackedStructPropertyMember,
     IsABitFieldOfThePropertyHoweverItsTypeIsWritten) {
  SimFixture f;
  const std::string kStructure(kPackedPropertyStructure);
  EXPECT_EQ(
      RunCapture(
          "package pk;\n  typedef " + kStructure + " st;\nendpackage\n" +
              "typedef " + kStructure + " ut;\n" + "pk::st sv;\n" +
              PackedPropertyClass("A", "pk::st") +
              PackedPropertyClass("B", "var type(pk::st)") +
              PackedPropertyClass("C", "var type(sv)") +
              PackedPropertyClass("D", kStructure) +
              PackedPropertyClass("E", "ut") +
              "module m;\n"
              "  A a = new; B b = new; C c = new; D d = new; E e = new;\n"
              "  initial begin\n" +
              PackedPropertyChecks("a", "A") + PackedPropertyChecks("b", "B") +
              PackedPropertyChecks("c", "C") + PackedPropertyChecks("d", "D") +
              PackedPropertyChecks("e", "E") +
              "  end\n"
              "endmodule\n",
          f),
      Repeated(kPackedPropertyLine, 5));
}

TEST(PackedStructPropertyMember,
     IsABitFieldOfThePropertyOfAClassDeclaredInEachPlace) {
  SimFixture f;
  const std::string kStructure(kPackedPropertyStructure);
  EXPECT_EQ(
      RunCapture("package pk;\n  typedef " + kStructure + " st;\n" +
                     PackedPropertyClass("Q", "st") + "endpackage\n" +
                     "interface ifc;\n  typedef " + kStructure + " it;\n" +
                     PackedPropertyClass("I", "it") + "  I iv = new;\n" +
                     "  initial begin\n    #1;\n" +
                     PackedPropertyChecks("iv", "I") + "  end\nendinterface\n" +
                     "module m;\n  import pk::*;\n" + "  typedef " +
                     kStructure + " mt;\n" + PackedPropertyClass("M", "mt") +
                     PackedPropertyClass("N", "st") +
                     PackedPropertyClass("K", "kt",
                                         "  typedef " + kStructure + " kt;\n") +
                     "  if (1) begin : g\n    typedef " + kStructure +
                     " gt;\n" + PackedPropertyClass("G", "gt") +
                     "    G gv = new;\n" + "    initial begin\n      #2;\n" +
                     PackedPropertyChecks("gv", "G") + "    end\n  end\n" +
                     "  ifc u();\n"
                     "  M mv = new; N nv = new; K kv = new; pk::Q qv = new;\n"
                     "  initial begin\n" +
                     PackedPropertyChecks("mv", "M") +
                     PackedPropertyChecks("nv", "N") +
                     PackedPropertyChecks("kv", "K") +
                     PackedPropertyChecks("qv", "pk::Q") + "  end\nendmodule\n",
                 f),
      Repeated(kPackedPropertyLine, 6));
}

TEST(PackedStructPropertyMember,
     AUnionsAndANestedStructuresMemberIsABitFieldOfTheProperty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package pk;\n"
                 "  typedef struct packed { logic [3:0] a; bit b; } st;\n"
                 "  typedef union packed { logic [4:0] w; st v; } un;\n"
                 "  typedef struct packed { st in; bit [2:0] z; } nt;\n"
                 "endpackage\n"
                 "class U; pk::un c; pk::nt n; static pk::nt sn; endclass\n"
                 "module m;\n"
                 "  U u = new;\n"
                 "  initial begin\n"
                 "    u.c = 0; u.c.v.a = 9;\n"
                 "    $write(\"%0d %0d \", u.c.w, u.c.v);\n"
                 "    u.c.w = 5'b10101;\n"
                 "    $write(\"%0d %0d \", u.c.v.a, u.c.v.b);\n"
                 "    u.n = 0; u.n.in.a = 26; u.n.z = 5;\n"
                 "    $write(\"%0d %0d \", u.n.in, u.n);\n"
                 "    U::sn = 0; U::sn.in.b = 1; U::sn.z = 2;\n"
                 "    $display(\"%0d\", U::sn);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "18 18 10 1 20 165 10\n");
}

TEST(PackedStructPropertyMember,
     AnInPlaceStructureOfAParameterizedClassTakesEachSpecializationsWidth) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class W #(int N = 2);\n"
                 "  struct packed { logic [N-1:0] a; bit b; } c;\n"
                 "  static struct packed { logic [N-1:0] a; bit b; } s;\n"
                 "endclass\n"
                 "module m;\n"
                 "  W #(4) w4 = new;\n"
                 "  W #() w2 = new;\n"
                 "  initial begin\n"
                 "    w4.c = 0; w4.c.a = 13; w2.c = 0; w2.c.a = 7;\n"
                 "    W#(4)::s = 0; W#(4)::s.b = 1;\n"
                 "    $display(\"%0d %0d %0d %0d %0d %0d\", w4.c, $bits(w4.c), "
                 "w2.c, $bits(w2.c), W#(4)::s, $bits(W#(4)::s));\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "26 5 6 3 1 5\n");
}

constexpr const char* kLocalMemberTypedefs =
    "    typedef logic [5:0] h_t;\n"
    "    typedef enum bit [5:0] {KA, KB} k_t;\n"
    "    typedef struct packed { k_t a; bit b; } sk_t;\n"
    "    typedef struct packed { h_t a; bit b; } sh_t;\n"
    "    typedef struct packed { sk_t n; h_t [1:0] w; } sn_t;\n"
    "    sk_t ks; sh_t hs; sn_t ns;\n";

constexpr const char* kLocalMemberWidths =
    "$bits(ks) == 7 && $bits(hs) == 7 && $bits(ns) == 19";

TEST(PackedStructSimulation,
     AMemberWrittenWithALocalTypedefNameTakesItsWidthInEachLocalScope) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(std::string("module m;\n"
                             "  typedef logic [3:0] h_t;\n"
                             "  typedef enum logic [1:0] {MA, MB} k_t;\n"
                             "  bit o1, o2, o3, o4;\n"
                             "  function automatic bit f();\n") +
                     kLocalMemberTypedefs + "    return " + kLocalMemberWidths +
                     ";\n"
                     "  endfunction\n"
                     "  task automatic tk(output bit o);\n" +
                     kLocalMemberTypedefs + "    o = " + kLocalMemberWidths +
                     ";\n"
                     "  endtask\n"
                     "  initial begin\n"
                     "    o1 = f(); tk(o2);\n"
                     "    begin\n" +
                     kLocalMemberTypedefs + "    o3 = " + kLocalMemberWidths +
                     ";\n"
                     "    end\n"
                     "    fork\n" +
                     kLocalMemberTypedefs + "    o4 = " + kLocalMemberWidths +
                     ";\n"
                     "    join\n"
                     "    $display(\"%0d%0d%0d%0d\", o1, o2, o3, o4);\n"
                     "  end\n"
                     "endmodule\n",
                 f),
      "1111\n");
}

TEST(PackedStructSimulation,
     TypedefMemberSizedByAClassParameterInAnyBoundTakesItsWidth) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("typedef logic [3:0] nib_t;\n"
                 "class Box #(int W = 2);\n"
                 "  struct packed { nib_t [0:W-1] a; logic y; } sa;\n"
                 "  struct packed { nib_t [1:0][W-1:0] b; logic y; } sb;\n"
                 "  struct packed { nib_t [1:0][0:W-1] c; logic y; } sc;\n"
                 "endclass\n"
                 "module t;\n"
                 "  Box #() b2 = new;\n"
                 "  Box #(3) b3 = new;\n"
                 "  initial\n"
                 "    $display(\"%0d %0d %0d %0d %0d %0d\", $bits(b2.sa), "
                 "$bits(b2.sb),\n"
                 "             $bits(b2.sc), $bits(b3.sa), $bits(b3.sb), "
                 "$bits(b3.sc));\n"
                 "endmodule\n",
                 f),
      "9 17 17 13 25 25\n");
}

TEST(PackedStructPropertyMember,
     AnInPlaceUnionAndPackedArrayOfAParameterizedClassTakeEachWidth) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class W #(int N = 2);\n"
                 "  union packed { logic [N-1:0] a; bit [N-1:0] b; } u;\n"
                 "  struct packed { logic [N-1:0] a; bit b; } [1:0] pa;\n"
                 "endclass\n"
                 "module m;\n"
                 "  W #(4) w4 = new;\n"
                 "  W #() w2 = new;\n"
                 "  initial begin\n"
                 "    w4.u = 0; w4.u.a = 4'b1011; w2.u = 0; w2.u.b = 2'b10;\n"
                 "    w4.pa = '1;\n"
                 "    $display(\"%0d %b %0d %b %0d %b %0d\", $bits(w4.u), "
                 "w4.u.b,\n"
                 "             $bits(w2.u), w2.u.a, $bits(w4.pa), w4.pa, "
                 "$bits(w2.pa));\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "4 1011 2 10 10 1111111111 6\n");
}

TEST(MemberOfAMemberOfAnElement, DISABLED_OneOfAPackagesArrayIsWritten) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p;
  typedef struct {int f;} in_t;
  typedef struct {in_t s;} out_t;
  out_t arr [2];
endpackage
module t;
  int i = 1;
  initial begin
    p::arr[i].s.f = 7;
    $display("%0d %0d", p::arr[1].s.f, p::arr[0].s.f);
  end
endmodule
)",
                       f),
            "7 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MemberOfAMemberOfAnElement,
     DISABLED_OneWithAParameterAsItsIndexIsWritten) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p;
  typedef struct {int f;} in_t;
  typedef struct {in_t s;} out_t;
  out_t arr [2];
endpackage
module t;
  localparam int P = 1;
  initial begin
    p::arr[P].s.f = 7;
    $display("%0d %0d", p::arr[1].s.f, p::arr[0].s.f);
  end
endmodule
)",
                       f),
            "7 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MemberOfAMemberOfAnElement, DISABLED_OneOfAnArrayOfTheUnitIsWritten) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct {int f;} in_t;
typedef struct {in_t s;} out_t;
out_t arr [2];
module t;
  int i = 1;
  initial begin
    arr[i].s.f = 7;
    $display("%0d %0d", arr[1].s.f, arr[0].s.f);
  end
endmodule
)",
                       f),
            "7 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MemberOfAMemberOfAnElement, DISABLED_OneOfAModulesArrayIsWritten) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  typedef struct {int f;} in_t;
  typedef struct {in_t s;} out_t;
  out_t arr [4];
  localparam int P = 2;
  int i = 0;
  initial begin
    arr[i].s.f = 7;
    arr[i + 1].s.f = 8;
    arr[P].s.f = 9;
    $display("%0d %0d %0d %0d", arr[0].s.f, arr[1].s.f, arr[2].s.f,
             arr[3].s.f);
  end
endmodule
)",
                       f),
            "7 8 9 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MemberOfAMemberOfAnElement,
     DISABLED_OneIsWrittenByANonblockingAssignment) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p;
  typedef struct {int f;} in_t;
  typedef struct {in_t s;} out_t;
  out_t arr [2];
endpackage
module t;
  int i = 1;
  initial begin
    p::arr[i].s.f <= 7;
    #1 $display("%0d %0d", p::arr[1].s.f, p::arr[0].s.f);
  end
endmodule
)",
                       f),
            "7 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MemberOfAMemberOfAnElement, OneWithALiteralIndexIsWritten) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p;
  typedef struct {int f;} in_t;
  typedef struct {in_t s; int g;} out_t;
  out_t arr [2];
endpackage
module t;
  initial begin
    p::arr[1].s.f = 7;
    $display("%0d %0d", p::arr[1].s.f, p::arr[0].s.f);
  end
endmodule
)",
                       f),
            "7 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MemberOfAMemberOfAnElement, OneIsRead) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p;
  typedef struct {int f;} in_t;
  typedef struct {in_t s; int g;} out_t;
  out_t arr [2];
endpackage
module t;
  import p::*;
  int i = 1;
  initial begin
    arr[1].s.f = 7;
    $display("%0d %0d", p::arr[i].s.f, p::arr[0].s.f);
  end
endmodule
)",
                       f),
            "7 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MemberOfAMemberOfAnElement, AMemberOfTheElementItselfIsWritten) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p;
  typedef struct {int f;} in_t;
  typedef struct {in_t s; int g;} out_t;
  out_t arr [2];
endpackage
module t;
  int i = 1;
  initial begin
    p::arr[i].g = 7;
    $display("%0d %0d", p::arr[1].g, p::arr[0].g);
  end
endmodule
)",
                       f),
            "7 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(OneBitByTwoNames, ASelectAndMembersThatShareNone) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  struct packed { logic [1:0] a; logic b; } s;
  assign s[0] = 1;
  assign s.a[1] = 0;
  initial s.a[0] = 1;
  initial #1 $display("%b", s);
endmodule
)",
                       f),
            "011\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(OneBitByTwoNames, ASelectOfNoElementWritesNone) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  typedef struct packed { logic [1:0] a; logic b; } two;
  two [0:1] v;
  assign v[5] = 1;
  assign v[0].a = 3;
  assign v[1].a = 2;
  initial #1 $display("%b", v);
endmodule
)",
                       f),
            "11x10x\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
