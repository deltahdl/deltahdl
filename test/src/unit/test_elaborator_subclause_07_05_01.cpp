#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(DynamicArrayNewValidation, NewSizeElaborates) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  int d[];\n"
             "  initial d = new[10];\n"
             "endmodule\n"));
}

TEST(DynamicArrayNewValidation, NewSizeWithInitElaborates) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  int d[];\n"
             "  int src[] = '{1, 2, 3};\n"
             "  initial d = new[5](src);\n"
             "endmodule\n"));
}

TEST(DynamicArrayNewValidation, NewZeroSizeElaborates) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  int d[];\n"
             "  initial d = new[0];\n"
             "endmodule\n"));
}

TEST(DynamicArrayNewValidation, DeclWithNewElaborates) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  int d[] = new[4];\n"
             "endmodule\n"));
}

TEST(DynamicArrayNewValidation, SelfReferenceResizeElaborates) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  int d[] = '{1, 2, 3};\n"
             "  initial d = new[6](d);\n"
             "endmodule\n"));
}

TEST(DynamicArrayNewValidation, NewStandsOnlyWhereItConstructsADynamicArray) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int d[];\n"
      "  int f[3];\n"
      "  int x;\n"
      "  wire w;\n"
      "  int arr3 [1][2][] = new [4];\n"
      "  int arr [2][];\n"
      "  struct { int m[]; } s;\n"
      "  assign w = new [2];\n"
      "  initial begin\n"
      "    d <= new [2];\n"
      "    f = new [3];\n"
      "    x = new [2];\n"
      "    d = new [2] + 1;\n"
      "    d = new [2];\n"
      "    arr[0] = new [4];\n"
      "    s.m = new [2];\n"
      "  end\n"
      "  task t(input int a[]); automatic int b[3] = new [3]; a = new [1]; "
      "endtask\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  const char* const kMisplaced = "'new' stands only as the whole right-hand";
  EXPECT_TRUE(ReportedError(diags, "'new' is assigned to 'arr3'", 6, "7.5.1"));
  EXPECT_TRUE(ReportedError(diags, kMisplaced, 9, "7.5.1"));
  EXPECT_TRUE(ReportedError(diags, kMisplaced, 11, "7.5.1"));
  EXPECT_TRUE(ReportedError(diags, "'new' is assigned to 'f'", 12, "7.5.1"));
  EXPECT_TRUE(ReportedError(diags, "'new' is assigned to 'x'", 13, "7.5.1"));
  EXPECT_TRUE(ReportedError(diags, kMisplaced, 14, "7.5.1"));
  EXPECT_TRUE(ReportedError(diags, "'new' is assigned to 'b'", 19, "7.5.1"));
  for (const auto& d : diags) {
    EXPECT_NE(d.loc.line, 15u) << d.message;
    EXPECT_NE(d.loc.line, 16u) << d.message;
    EXPECT_NE(d.loc.line, 17u) << d.message;
    EXPECT_EQ(d.message.find("'new' is assigned to 'a'"), std::string::npos);
  }
}

TEST(DynamicArrayNewValidation,
     NewOnAnAssociativeArrayOrPastADynamicDimension) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  int aa [int]; int sa [string]; int arr [2][][];\n"
      "  int arr3 [1][2][] = new [4];\n"
      "  initial begin\n"
      "    aa = new[2];\n"
      "    sa = new[2];\n"
      "    arr[0] = new[4];\n"
      "    arr[0][1][1] = new[2];\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(diags, "'arr3', which is neither a dynamic array",
                            3, "7.5.1"));
  EXPECT_TRUE(ReportedError(diags, "'aa', which is neither a dynamic array", 5,
                            "7.5.1"));
  EXPECT_TRUE(ReportedError(diags, "'sa', which is neither a dynamic array", 6,
                            "7.5.1"));
  EXPECT_TRUE(ReportedError(diags, "'arr', which is neither a dynamic array", 8,
                            "7.5.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 4u);
}

TEST(DynamicArrayNewValidation, ANameHidesTheArrayOnlyWithinItsOwnScope) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  class C; endclass\n"
      "  int d [], e [], f [];\n"
      "  C h;\n"
      "  initial begin\n"
      "    begin int d; end\n"
      "    d = new[2];\n"
      "    fork int e; join\n"
      "    e = new[2];\n"
      "    for (int f = 0; f < 2; f++) ;\n"
      "    f = new[2];\n"
      "    begin int h; end\n"
      "    h = new;\n"
      "  end\n"
      "endmodule\n",
      f);
  for (const auto& d : f.diag.Diagnostics()) {
    EXPECT_EQ(d.message.find("'new' is assigned to"), std::string::npos)
        << d.loc.line;
  }
}

TEST(DynamicArrayNewValidation, TheNearestDeclarationOfTheTargetIsJudged) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  int d [], f [], s;\n"
      "  initial begin\n"
      "    begin int s []; s = new[2]; end\n"
      "    s = new[2];\n"
      "    for (int d = 0; d < 1; d++) d = new[2];\n"
      "    for (int i = 0, f = 0; i < 1; i++) f = new[2];\n"
      "    for (int i = 0; i < 1; i++) d = new[2];\n"
      "    for (s = 0; s < 1; s++) d = new[2];\n"
      "    begin int d; begin d = new[2]; end end\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(diags, "'new' is assigned to 's'", 5, "7.5.1"));
  EXPECT_TRUE(ReportedError(diags, "'new' is assigned to 'd'", 6, "7.5.1"));
  EXPECT_TRUE(ReportedError(diags, "'new' is assigned to 'f'", 7, "7.5.1"));
  EXPECT_TRUE(ReportedError(diags, "'new' is assigned to 'd'", 10, "7.5.1"));
  for (uint32_t line : {4u, 8u, 9u}) {
    EXPECT_FALSE(ReportedError(diags, "'new' is assigned to", line, "7.5.1"))
        << line;
  }
}

TEST(DynamicArrayNewValidation, NewSizesEnumsAndChandlesHoweverTheyAreNamed) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  typedef enum {A, B} e_t;\n"
      "  typedef e_t ed_t [];\n"
      "  typedef enum {C, D} own_t [];\n"
      "  typedef chandle c_t;\n"
      "  typedef c_t cd_t [];\n"
      "  e_t e []; ed_t t1 = new[2]; own_t t2; c_t c []; cd_t t3;\n"
      "  chandle r [2][]; own_t n [2];\n"
      "  initial begin\n"
      "    e_t l [];\n"
      "    l = new[1]; e = new[2]; t1 = new[3]; t2 = new[2];\n"
      "    c = new[2]; t3 = new[1]; r[0] = new[4]; n[1] = new[2];\n"
      "  end\n"
      "  function void g(); e_t m []; m = new[2]; endfunction\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArrayNewValidation, NewOnASingleEnumOrChandleIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  typedef enum {A, B} e_t;\n"
      "  typedef chandle c_t; typedef chandle c2_t [2];\n"
      "  typedef e_t ed_t [];\n"
      "  typedef enum {C, D} own_t [];\n"
      "  e_t e; enum {F, G} w; chandle h; c_t c; ed_t d; own_t o; c2_t v;\n"
      "  own_t p [2]; e_t i = new[2];\n"
      "  initial begin\n"
      "    e = new[2];\n"
      "    w = new[2];\n"
      "    h = new[2];\n"
      "    c = new[2];\n"
      "    d[0] = new[2];\n"
      "    o[0] = new[2];\n"
      "    begin automatic e_t b = new[2]; end\n"
      "    for (e_t k = new[2]; k == A; ) ;\n"
      "    v[0] = new[2];\n"
      "    p[1][0] = new[2];\n"
      "  end\n"
      "  function e_t g(); return new[2]; endfunction\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  struct Place {
    const char* name;
    uint32_t line;
  };
  for (const Place& place :
       {Place{"i", 7}, Place{"e", 9}, Place{"w", 10}, Place{"h", 11},
        Place{"c", 12}, Place{"d", 13}, Place{"o", 14}, Place{"b", 15},
        Place{"k", 16}, Place{"v", 17}, Place{"p", 18}}) {
    EXPECT_TRUE(ReportedError(
        diags, std::string(place.name) + "', which is neither a dynamic array",
        place.line, "7.5.1"))
        << place.name;
  }
  for (const auto& d : diags) {
    EXPECT_EQ(d.message.find("assigned to enum variable"), std::string::npos)
        << d.loc.line;
    EXPECT_EQ(d.message.find("chandle can only be"), std::string::npos)
        << d.loc.line;
  }
  EXPECT_TRUE(ReportedError(
      diags, "integer returned from enum function 'g' without cast", 20,
      "6.19.3"));
}

TEST(DynamicArrayNewValidation, DimensionWithoutAnIndexOnTheLeftIsReported) {
  ElabFixture f;
  bool parse_failed = false;
  ElaborateSrcReportingParse(
      "module t;\n"
      "  int arr [2][][];\n"
      "  initial arr[0][] = new[2];\n"
      "endmodule\n",
      f, "", parse_failed);
  EXPECT_TRUE(parse_failed);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "expected expression", 3, "11.2"));
}

TEST(DynamicArrayNewValidation,
     DISABLED_InitializerNotAssignmentCompatibleIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  int d []; string s [3]; logic [31:0] l [3]; int aa [int]; "
      "int m [2][2];\n"
      "  int e [] = new[3](s);\n"
      "  initial begin\n"
      "    d = new[3](5);\n"
      "    d = new[3](s);\n"
      "    d = new[3](l);\n"
      "    d = new[3](aa);\n"
      "    d = new[2](m);\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  for (uint32_t line : {3u, 5u, 6u, 7u, 8u, 9u}) {
    EXPECT_TRUE(ReportedError(diags, "assignment compatible", line, "7.5.1"))
        << line;
  }
}

TEST(DynamicArrayNewValidation,
     InitializerOfAnEquivalentElementTypeIsAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  bit signed [31:0] b [3]; int q [$]; int d [];\n"
      "  int e [] = new[3](b);\n"
      "  initial begin d = new[3](b); d = new[2](q); d = new[4](e); end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArrayNewValidation, ANewWithoutASizeIsReportedWhereverTheArrayIs) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n"
      "  int pd [] = new;\n"
      "  function automatic void pf(); pd = new(3); endfunction\n"
      "endpackage\n"
      "int ud [] = new(3);\n"
      "function automatic void uf(); ud = new; endfunction\n"
      "class C;\n"
      "  int cd [] = new;\n"
      "  function void m(); cd = new(3); endfunction\n"
      "  function void n(); this.cd = new; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  typedef int da_t [];\n"
      "  int d [] = new;\n"
      "  int e [] = new(3);\n"
      "  da_t n;\n"
      "  int aq [2][], src [3], fx [2];\n"
      "  struct { int m []; } s;\n"
      "  C c = new;\n"
      "  initial begin\n"
      "    automatic int l [] = new(3);\n"
      "    d = new;\n"
      "    d = new(3);\n"
      "    n = new;\n"
      "    aq[0] = new(3);\n"
      "    c.cd = new(3);\n"
      "    s.m = new;\n"
      "    d = new(src);\n"
      "    p::pd = new;\n"
      "    d = new c;\n"
      "    fx = new;\n"
      "  end\n"
      "  function automatic void g(); int k [] = new; endfunction\n"
      "  if (1) begin : b\n"
      "    int gd [] = new;\n"
      "    initial gd = new(3);\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  struct Place {
    const char* name;
    uint32_t line;
  };
  for (const Place& place :
       {Place{"pd", 2},   Place{"pd", 3},  Place{"ud", 5},
        Place{"ud", 6},   Place{"cd", 8},  Place{"cd", 9},
        Place{"cd", 10},  Place{"d", 14},  Place{"e", 15},
        Place{"l", 21},   Place{"d", 22},  Place{"d", 23},
        Place{"n", 24},   Place{"aq", 25}, Place{"c.cd", 26},
        Place{"s.m", 27}, Place{"d", 28},  Place{"p::pd", 29},
        Place{"d", 30},   Place{"k", 33},  Place{"gd", 35},
        Place{"gd", 36}}) {
    EXPECT_TRUE(ReportedError(
        diags,
        "'new' is assigned to '" + std::string(place.name) +
            "', a dynamic array, without a size in square brackets",
        place.line, "7.5.1"))
        << place.name << " " << place.line;
  }
  EXPECT_TRUE(ReportedError(
      diags,
      "'new' is assigned to 'fx', which is neither a dynamic array nor a "
      "class handle",
      31, "7.5.1"));
}

TEST(DynamicArrayNewValidation, ANewWithoutASizeStandsForAClassHandle) {
  ElabFixture f;
  ElaborateSrc(
      "class C;\n"
      "  int x;\n"
      "  function new(int v = 0); x = v; endfunction\n"
      "endclass\n"
      "class H;\n"
      "  C hs [];\n"
      "  C one = new(3);\n"
      "  function void m();\n"
      "    hs = new[2]; hs[0] = new; hs[1] = new(4); one = new;\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  typedef C ca_t [];\n"
      "  C h, hs [], hf [2];\n"
      "  ca_t hn;\n"
      "  int d [], src [3];\n"
      "  H o = new;\n"
      "  initial begin\n"
      "    automatic C l = new(3);\n"
      "    h = new; h = new(3); h = new l;\n"
      "    hs = new[2]; hs[0] = new; hs[1] = new(4);\n"
      "    hn = new[1]; hn[0] = new; hf[0] = new(5);\n"
      "    o.hs = new[2]; o.hs[0] = new(6); o.one = new;\n"
      "    d = new[3]; d = new[3](src);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArrayNewValidation, AHandleThatHidesADynamicArrayTakesAPlainNew) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  class C; endclass\n"
      "  int d [];\n"
      "  initial begin\n"
      "    begin C d; d = new; end\n"
      "    d = new;\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_FALSE(ReportedError(diags, "'new' is assigned to 'd'", 5, "7.5.1"));
  EXPECT_TRUE(ReportedError(diags, "'new' is assigned to 'd'", 6, "7.5.1"));
}

}  // namespace
