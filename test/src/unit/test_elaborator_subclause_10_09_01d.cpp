#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string WithItems(std::string source, std::string_view items) {
  const std::string kMarker = "ITEMS";
  return source.replace(source.find(kMarker), kMarker.size(), items);
}

void ExpectOnlyTheExtraItemReported(const std::string& source,
                                    bool every_module_a_top) {
  ElabFixture accepted;
  ElaborateWithPreprocessor(WithItems(source, "1, 2"), accepted, "",
                            every_module_a_top);
  EXPECT_FALSE(accepted.has_errors) << source;
  const std::string kSrc = WithItems(source, "1, 2, 3");
  ElabFixture f;
  ElaborateWithPreprocessor(kSrc, f, "", every_module_a_top);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "assignment pattern has 3 elements, but array dimension requires 2",
      LineHolding(kSrc, "'{1"), "10.9.1"))
      << kSrc;
}

constexpr const char* kTargetsFoundPastOtherNames[] = {
    "module f;\n  int other;\nendmodule\n"
    "module d;\n  int a [2];\nendmodule\n"
    "module e;\n  initial s.a = '{ITEMS};\nendmodule\n"
    "module c;\n  f s ();\n  e w ();\nendmodule\n"
    "module t;\n  d s ();\n  c u ();\nendmodule\n",
    "module c (input logic k, output int o [2]);\nendmodule\n"
    "module t;\n  c u1 (.k(1'b0));\n  initial u1.o = '{ITEMS};\nendmodule\n",
    "module c;\n  int other;\n  logic [7:0] pa [2];\nendmodule\n"
    "module t;\n  c u1 ();\n  initial u1.pa = '{ITEMS};\nendmodule\n",
    "typedef real r_t;\nmodule c;\n  r_t ra [2];\nendmodule\n"
    "module t;\n  c u1 ();\n  initial u1.ra = '{ITEMS};\nendmodule\n",
    "module c;\n  wire [7:0] wa [2];\nendmodule\n"
    "module t;\n  c u1 ();\n  assign u1.wa = '{ITEMS};\nendmodule\n",
    "module t;\n  if (1) begin : g\n    localparam int K = 2;\n"
    "    wire [7:0] gn [K];\n  end\n  assign g.gn = '{ITEMS};\n"
    "endmodule\n",
    "module t;\n  for (genvar i = 0; i < 2; i++) begin : f\n"
    "    wire [7:0] fn [i + 1];\n  end\n  assign f[1].fn = '{ITEMS};\n"
    "endmodule\n",
    "module t;\n  if (1) begin : g\n    logic [1:0] gv;\n  end\n"
    "  initial g.gv = '{ITEMS};\nendmodule\n",
    "package other;\nendpackage\n"
    "class C;\n  localparam int N = 2;\n  int p [N];\nendclass\n"
    "module t;\n  C h;\n  initial h.p = '{ITEMS};\nendmodule\n",
    "module t;\n  initial begin\n    typedef int i_t;\n    begin : blk\n"
    "      int x [3];\n    end\n  end\n  initial begin : other\n    int y;\n"
    "  end\n  initial fork\n    begin : blk\n      int x [2];\n    end\n"
    "    begin : z\n    end\n  join\n  initial blk.x = '{ITEMS};\n"
    "endmodule\n",
    "module t;\n  initial begin : blk\n    typedef int i_t;\n    int y;\n"
    "    int x [2];\n  end\n  initial blk.x = '{ITEMS};\nendmodule\n",
    "module t;\n  initial begin : blk\n    localparam type T = int;\n"
    "    int x [2];\n  end\n  initial blk.x = '{ITEMS};\nendmodule\n",
    "module e;\n  initial blk.x = '{ITEMS};\nendmodule\n"
    "module c;\n  initial begin : blk\n    int y;\n  end\n  e w ();\n"
    "endmodule\n"
    "module t;\n  initial begin : blk\n    int x [2];\n  end\n  c u ();\n"
    "endmodule\n",
    "module t;\n  if (1) begin : h\n    initial begin : blk\n"
    "      int x [3];\n    end\n  end\n  if (1) begin : g\n"
    "    initial begin : blk\n      int x [2];\n    end\n  end\n"
    "  initial g.blk.x = '{ITEMS};\nendmodule\n",
    "module t;\n  task tk(input int b, input int a [2]);\n  endtask\n"
    "  initial tk.a = '{ITEMS};\nendmodule\n",
    "module t;\n  class C;\n    extern function void f();\n  endclass\n"
    "  function void C::f();\n  endfunction\n  task tk;\n    int x [2];\n"
    "  endtask\n  initial tk.x = '{ITEMS};\nendmodule\n",
    "interface ifc;\n  int ia [2];\nendinterface\n"
    "module c (input logic k, ifc ip);\n  initial ip.ia = '{ITEMS};\n"
    "endmodule\n"
    "module t;\n  ifc i ();\n  c u (.k(1'b0), .ip(i));\nendmodule\n",
    "interface ifc;\n  int ia [2];\nendinterface\n"
    "module c (ifc ip);\n  initial ip.ia = '{ITEMS};\nendmodule\n"
    "module t;\n  ifc i [2] ();\n"
    "  for (genvar g = 0; g < 2; g++) begin : gb\n"
    "    c u (.ip(i[g]));\n  end\nendmodule\n",
    "module d;\n  int ua [2];\nendmodule\n"
    "module e;\n  initial u[1].ua = '{ITEMS};\nendmodule\n"
    "module c;\n  e w ();\nendmodule\n"
    "module t;\n  d u [2] ();\n  c x ();\nendmodule\n",
    "module t (input var int k, output int o [2]);\n"
    "  initial o = '{ITEMS};\nendmodule\n",
    "module t;\n  typedef enum {g_a_b} e_t;\n  if (1) begin : g_a\n"
    "    int b [2];\n  end\n  initial g_a.b = '{ITEMS};\nendmodule\n",
    "typedef struct { int a; } s_t;\n"
    "module t (output var s_t g_x);\n  if (1) begin : g\n"
    "    int x [2];\n  end\n  initial g.x = '{ITEMS};\nendmodule\n",
};

TEST(ArrayPatternCounts, ATargetIsFoundPastEveryNameThatIsNotIt) {
  for (const char* source : kTargetsFoundPastOtherNames)
    ExpectOnlyTheExtraItemReported(source, false);
}

constexpr const char* kTargetsNamedThroughSuperOrThis[] = {
    "class B;\n  int q [2];\nendclass\nclass D extends B;\n  int q [3];\n"
    "  function void f();\n    super.q = '{ITEMS};\n  endfunction\n"
    "endclass\n",
    "class B #(int N = 3);\n  int q [N];\nendclass\n"
    "class D extends B #(2);\n  function void f();\n"
    "    super.q = '{ITEMS};\n  endfunction\nendclass\n",
    "class A;\n  int q [2];\nendclass\nclass B extends A;\nendclass\n"
    "class D extends B;\n  int q [3];\n  function void f();\n"
    "    super.q = '{ITEMS};\n  endfunction\nendclass\n",
    "module t;\n  class B;\n    int q [2];\n  endclass\n"
    "  class D extends B;\n    int q [3];\n    function void f();\n"
    "      super.q = '{ITEMS};\n    endfunction\n  endclass\nendmodule\n",
    ("module t;\n  class D;\n    int q [2];\n    function void f();\n"
     "      this.q = '{ITEMS};\n    endfunction\n  endclass\nendmodule\n"),
};

TEST(ArrayPatternCounts, SuperNamesTheBaseClasssPropertyAndThisTheOwn) {
  for (const char* source : kTargetsNamedThroughSuperOrThis)
    ExpectOnlyTheExtraItemReported(source, false);
}

constexpr const char* kScopedClassTargets[] = {
    "class C;\nendclass\npackage pk;\n  class C;\n    int p [2];\n"
    "  endclass\nendpackage\nmodule t;\n  pk::C h;\n"
    "  initial h.p = '{ITEMS};\nendmodule\n",
    "class Outer;\n  class Inner;\n    int p [2];\n  endclass\nendclass\n"
    "module t;\n  Outer::Inner h;\n  initial h.p = '{ITEMS};\nendmodule\n",
    "package pk;\n  class C;\n    static int sp [2];\n  endclass\n"
    "  function automatic void f();\n    C::sp = '{ITEMS};\n  endfunction\n"
    "endpackage\nmodule t;\nendmodule\n",
};

TEST(ArrayPatternCounts, AScopedClassNameGivesItsOwnPropertysCount) {
  for (const char* source : kScopedClassTargets)
    ExpectOnlyTheExtraItemReported(source, false);
}

TEST(ArrayPatternCounts, SuperInAClassWithNoBaseIsReportedForItsUse) {
  ElabFixture f;
  ElaborateSrc(
      "class C;\n"
      "  int q [2];\n"
      "  function void f();\n"
      "    super.q = '{1, 2, 3};\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'super' shall only be used in a derived class", 3,
                            "8.15"));
}

TEST(ArrayPatternCounts, SuperOutsideAClassIsReportedForItsUse) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  int q [2];\n"
      "  initial super.q = '{1, 2, 3};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "'this' has no object to refer to outside a non-static class method", 3,
      "8.11"));
}

TEST(ArrayPatternCounts, AnotherTopLevelModuleRootsAHierarchicalTarget) {
  ExpectOnlyTheExtraItemReported(
      "module other;\n  int oa [2];\nendmodule\n"
      "module t;\n  initial other.oa = '{ITEMS};\nendmodule\n",
      true);
}

struct ExpectedReport {
  std::string_view message;
  uint32_t line;
  std::string_view subclause;
};

void ExpectReported(const std::string& src,
                    const std::vector<ExpectedReport>& reports) {
  SCOPED_TRACE(src);
  ElabFixture f;
  Elaborate(src, f);
  for (const ExpectedReport& report : reports) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), report.message, report.line,
                              report.subclause));
  }
  EXPECT_EQ(f.diag.ErrorCount(), reports.size());
}

}  // namespace

constexpr const char* kMembersReachedThroughAnotherName[] = {
    "typedef struct { int a [2]; } in_t;\n"
    "typedef struct { in_t t; } out_t;\nmodule t;\n  out_t s;\n"
    "  initial s.t.a = '{ITEMS};\nendmodule\n",
    "typedef struct { int a [2]; } s_t;\nmodule t;\n  s_t s [2];\n"
    "  initial s[1].a = '{ITEMS};\nendmodule\n",
    "typedef struct { int a [2]; } s_t;\nmodule t (output s_t p);\n"
    "  initial p.a = '{ITEMS};\nendmodule\n",
    "typedef struct { int a [2]; } s_t;\nclass C;\n  s_t s;\nendclass\n"
    "module t;\n  C h;\n  initial h.s.a = '{ITEMS};\nendmodule\n",
    "class D;\n  int p [2];\nendclass\nclass C;\n  D g;\nendclass\n"
    "module t;\n  C h;\n  initial h.g.p = '{ITEMS};\nendmodule\n",
    "typedef struct { int a [2]; } s_t;\nclass C;\n  s_t s;\n"
    "  function void f();\n    this.s.a = '{ITEMS};\n  endfunction\n"
    "endclass\nmodule t;\nendmodule\n",
    "typedef struct { int a [2]; } s_t;\nmodule t;\n"
    "  initial begin : blk\n    s_t s;\n  end\n"
    "  initial blk.s.a = '{ITEMS};\nendmodule\n",
    "typedef struct { int a [2]; } s_t;\nmodule t;\n"
    "  initial begin : blk\n    s_t s [2];\n  end\n"
    "  initial blk.s[1].a = '{ITEMS};\nendmodule\n",
    "typedef struct { int a [2]; } s_t;\nmodule c;\n  s_t s;\nendmodule\n"
    "module t;\n  c u1 ();\n  initial u1.s.a = '{ITEMS};\nendmodule\n",
    "typedef struct { int a [2]; } s_t;\nmodule c;\n  s_t s;\nendmodule\n"
    "module t;\n  c u [2] ();\n  initial u[1].s.a = '{ITEMS};\nendmodule\n",
    "typedef struct { int a [2]; } s_t;\nmodule t;\n"
    "  if (1) begin : g\n    s_t q;\n    s_t s;\n"
    "    initial s.a = '{ITEMS};\n  end\nendmodule\n",
    "typedef struct { logic [7:0] a [2]; } n_t;\nmodule t;\n"
    "  wire n_t n;\n  assign n.a = '{ITEMS};\nendmodule\n",
};

TEST(ArrayPatternCounts, AMemberReachedThroughAnotherNameGivesItsOwnCount) {
  for (const char* source : kMembersReachedThroughAnotherName)
    ExpectOnlyTheExtraItemReported(source, false);
}

constexpr const char* kMembersPastAVariableIndex[] = {
    "typedef struct { int a [2]; } s_t;\nmodule t;\n  int k;\n"
    "  initial begin : blk\n    s_t s [2];\n  end\n"
    "  initial blk.s[k].a = '{ITEMS};\nendmodule\n",
    "typedef struct { int a [2]; } s_t;\nmodule t;\n  int k;\n"
    "  initial begin : blk\n    s_t m [2][2];\n  end\n"
    "  initial blk.m[k][0].a = '{ITEMS};\nendmodule\n",
    "typedef struct { int a [2]; } s_t;\nmodule c;\n  s_t s [2];\n"
    "endmodule\nmodule t;\n  c u1 ();\n  int k;\n"
    "  initial u1.s[k].a = '{ITEMS};\nendmodule\n",
};

TEST(ArrayPatternCounts, AMemberPastAVariableIndexGivesItsOwnCount) {
  for (const char* source : kMembersPastAVariableIndex)
    ExpectOnlyTheExtraItemReported(source, false);
}

constexpr const char* kElementsOfAnInterfacePortArray[] = {
    "interface ifc;\n  int ia [2];\nendinterface\n"
    "module c (input logic k, ifc ip [2]);\n"
    "  initial ip[1].ia = '{ITEMS};\nendmodule\n"
    "module t;\n  ifc other [2] ();\n  ifc i [2] ();\n"
    "  c u (.k(1'b0), .ip(i));\nendmodule\n",
    "interface ifc;\n  int ia [2];\nendinterface\n"
    "module c (ifc ip [1:2]);\n  initial ip[1].ia = '{ITEMS};\nendmodule\n"
    "module t;\n  ifc i [3:2] ();\n  c u (.ip(i));\nendmodule\n",
    "interface ifc;\n  int ia [2];\nendinterface\n"
    "module c (ifc ip [2:1]);\n  initial ip[2].ia = '{ITEMS};\nendmodule\n"
    "module t;\n  ifc i [3:4] ();\n  c u (.ip(i));\nendmodule\n",
    "interface ifc;\n  int ia [2];\nendinterface\n"
    "module c (ifc ip [2]);\n  initial ip[1].ia = '{ITEMS};\nendmodule\n"
    "module mid (ifc mp [2:3]);\n  c u (.ip(mp));\nendmodule\n"
    "module t;\n  ifc i [4:5] ();\n  mid m (.mp(i));\nendmodule\n",
    "interface ifc;\n  int ia [2];\nendinterface\n"
    "module c (ifc ip [2]);\n  initial ip[1].ia = '{ITEMS};\nendmodule\n"
    "module t;\n  if (1) begin : g\n    ifc i [4:5] ();\n    c u (.ip(i));\n"
    "  end\nendmodule\n",
    "interface ifc;\n  int ia [2];\nendinterface\n"
    "module c (ifc ip [2]);\n  initial ip[1].ia = '{ITEMS};\nendmodule\n"
    "module t;\n  module n;\n    ifc i [4:5] ();\n    c u (.ip(i));\n"
    "  endmodule\n  n m ();\nendmodule\n",
};

TEST(ArrayPatternCounts, AnElementOfAnInterfacePortArrayGivesItsOwnCount) {
  for (const char* source : kElementsOfAnInterfacePortArray)
    ExpectOnlyTheExtraItemReported(source, false);
}

constexpr const char* kTypesNamedInsideAClass[] = {
    "typedef struct { int b [3]; } s_t;\nclass C;\n"
    "  typedef struct { int a [2]; } s_t;\n  s_t s;\n"
    "  function void f();\n    s.a = '{ITEMS};\n  endfunction\n"
    "endclass\nmodule t;\nendmodule\n",
    "class B;\n  typedef struct { int a [2]; } s_t;\nendclass\n"
    "class D extends B;\n  s_t s;\n  function void f();\n"
    "    s.a = '{ITEMS};\n  endfunction\nendclass\nmodule t;\nendmodule\n",
    "class Outer;\n  class Inner;\n    int p [2];\n  endclass\n"
    "  Inner h;\n  function void f();\n    h.p = '{ITEMS};\n"
    "  endfunction\nendclass\nmodule t;\nendmodule\n",
    "class C;\n  typedef int arr_t [2];\n  arr_t q;\nendclass\n"
    "module t;\n  C h;\n  initial h.q = '{ITEMS};\nendmodule\n",
    "typedef struct { int a [2]; } s_t;\nclass C;\n  typedef int x_t;\n"
    "  s_t s;\n  function void f();\n    s.a = '{ITEMS};\n"
    "  endfunction\nendclass\nmodule t;\nendmodule\n",
    "package pk;\n  class D;\n    int p [2];\n  endclass\nendpackage\n"
    "class C;\n  pk::D g;\n  function void f();\n    g.p = '{ITEMS};\n"
    "  endfunction\nendclass\nmodule t;\nendmodule\n",
};

TEST(ArrayPatternCounts, ATypeNamedInsideAClassIsTheClasssOwn) {
  for (const char* source : kTypesNamedInsideAClass)
    ExpectOnlyTheExtraItemReported(source, false);
}

TEST(ArrayPatternCounts, AnAutomaticTasksItemIsReportedForItsPath) {
  const std::string kSrc =
      "module t;\n  task automatic tk;\n    int x [2];\n  endtask\n"
      "  initial tk.x = '{1, 2, 3};\nendmodule\n";
  ElabFixture f;
  ElaborateWithPreprocessor(kSrc, f, "", false);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "hierarchical reference to object in automatic task is not permitted", 5,
      "13.3.1"));
}

TEST(ArrayPatternCounts, ARootedNameSkipsALocalInstanceOfTheTopsName) {
  ExpectOnlyTheExtraItemReported(
      "module c;\n  int a [3];\nendmodule\n"
      "module d;\n  int a [2];\nendmodule\n"
      "module m;\n  c d ();\n  initial $root.d.a = '{ITEMS};\nendmodule\n",
      true);
}

TEST(ArrayPatternCounts, ATaskOfAnAutomaticModuleIsReportedForItsPath) {
  const std::string kSrc =
      "module automatic t;\n  task tk;\n    int x [2];\n  endtask\n"
      "  initial tk.x = '{1, 2, 3};\nendmodule\n";
  ElabFixture f;
  ElaborateWithPreprocessor(kSrc, f, "", false);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "hierarchical reference to object in automatic task is not permitted", 5,
      "13.3.1"));
}

TEST(ArrayPatternCounts,
     AStaticVariableOfAnAutomaticModulesBlockGivesItsCount) {
  ExpectOnlyTheExtraItemReported(
      "module automatic t;\n  initial begin : blk\n    static int x [2];\n"
      "  end\n  initial blk.x = '{ITEMS};\nendmodule\n",
      false);
}

TEST(ArrayPatternKeyElaboration, AKeyOutsideTheBoundsCoversNoElement) {
  ElabFixture f;
  ElaborateSrc(
      "module m(input var int p [3]);\n"
      "endmodule\n"
      "module t;\n"
      "  int a [3] = '{0: 1, 1: 2, 5: 3};\n"
      "  int b [1:3] = '{0: 1, 1: 2, 2: 3};\n"
      "  int c [3:1] = '{0: 1, 1: 2, 2: 3};\n"
      "  int q [3][$];\n"
      "  initial q = '{0: '{1}, 1: '{2}, 5: '{3}};\n"
      "  m u(.p('{0: 1, 1: 2, 5: 3}));\n"
      "endmodule\n",
      f);
  for (const int kLine : {4, 5, 6, 8, 9}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "keyed array pattern does not cover all elements",
                              kLine, "10.9.1"))
        << kLine;
  }
}

TEST(ArrayPatternKeyElaboration, KeysWithinTheBoundsCoverEveryElement) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input var int p [1:3]);\n"
      "endmodule\n"
      "module t;\n"
      "  parameter P = 2;\n"
      "  int d [1:3] = '{1: 1, 2: 2, 3: 3};\n"
      "  int e [3] = '{0: 1, 1: 2, P: 3};\n"
      "  int g [3:1] = '{3: 1, 2: 2, 1: 3};\n"
      "  m u(.p('{1: 1, 2: 2, 3: 3}));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayPatternKeyElaboration,
     AnIndexKeyIsJudgedByItsValueHoweverItIsWritten) {
  ElabFixture f;
  Elaborate(
      "package pk;\n"
      "  localparam int K = 1;\n"
      "  typedef int idx_t;\n"
      "  function automatic int idx(int n);\n"
      "    return n;\n"
      "  endfunction\n"
      "endpackage\n"
      "module t;\n"
      "  localparam int Z = 0, Y = 0, P = 5;\n"
      "  typedef enum {RED, GREEN} color_t;\n"
      "  int a0 [2] = '{Z: 1, 0: 2};\n"
      "  int a1 [2] = '{P: 1, 1: 2};\n"
      "  int a2 [2] = '{Z: 1, pk::K - 1: 2};\n"
      "  int a3 [2] = '{Z + 1: 1, pk::K: 2};\n"
      "  int a4 [2] = '{GREEN: 1, 1: 2};\n"
      "  int a5 [2] = '{int'(1): 1, 1: 2};\n"
      "  int a6 [2] = '{pk::K: 1, Z: 2};\n"
      "  int a7 [2] = '{GREEN: 1, RED: 2};\n"
      "  int a8 [2] = '{int'(1): 1, pk::idx_t'(0): 2};\n"
      "  int a9 [2] = '{pk::idx(Z): 1, pk::idx(Z + 1): 2};\n"
      "  int a10 [2] = '{Z: 1, Y: 2};\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(diags, "duplicate index key '0' in array pattern",
                 {11, 13, 21}, "10.9.1");
  ExpectErrorsOn(diags, "duplicate index key '1' in array pattern",
                 {14, 15, 16}, "10.9.1");
  ExpectErrorsOn(diags, "keyed array pattern does not cover all elements",
                 {11, 12, 13, 14, 15, 16, 21}, "10.9.1");
  ExpectNoErrorOn(diags, {17, 18, 19, 20});
}

TEST(ArrayPatternKeyElaboration, ABlocksOwnConstantIsTheIndexItsKeyNames) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  localparam int Z = 0, P = 5;\n"
      "  int x [2];\n"
      "  initial begin\n"
      "    localparam int Z = 1;\n"
      "    x = '{Z: 1, 0: 2};\n"
      "    x = '{Z: 1, 1: 2};\n"
      "  end\n"
      "  if (1) begin : g\n"
      "    localparam int P = 0;\n"
      "    int y0 [2] = '{P: 1, 1: 2};\n"
      "    int y1 [2] = '{P: 1, 0: 2};\n"
      "    initial x = '{P: 1, 1: 2};\n"
      "    initial x = '{P: 1, 0: 2};\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(diags, "duplicate index key '1' in array pattern", {7},
                 "10.9.1");
  ExpectErrorsOn(diags, "duplicate index key '0' in array pattern", {12, 14},
                 "10.9.1");
  ExpectErrorsOn(diags, "keyed array pattern does not cover all elements",
                 {7, 12, 14}, "10.9.1");
  ExpectNoErrorOn(diags, {6, 11, 13});
}

TEST(ArrayPatternKeyElaboration,
     AKeyThatASpecializationDecidesIsNoOtherKeysIndex) {
  ElabFixture f;
  Elaborate(
      "package pk;\n"
      "  function automatic int idx(int n);\n"
      "    return n;\n"
      "  endfunction\n"
      "endpackage\n"
      "class C #(parameter int N = 1);\n"
      "  int a [2] = '{N: 1, 1: 2};\n"
      "  int b [2] = '{N: 1, N: 2};\n"
      "  int c [2] = '{pk::idx(N): 1, pk::idx(N + 1): 2};\n"
      "  function void go();\n"
      "    a = '{N: 1, 1: 2};\n"
      "    a = '{N: 1, N: 2};\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  C #(0) h;\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(diags, "duplicate index key 'N' in array pattern", {8, 12},
                 "10.9.1");
  ExpectErrorsOn(diags, "keyed array pattern does not cover all elements",
                 {8, 12}, "10.9.1");
  ExpectNoErrorOn(diags, {7, 9, 11});
}

TEST(ArrayPatternKeyElaboration,
     KeysThatDifferAboveTheirLow64BitsAreTwoIndexes) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  typedef bit [99:0] wide_t;\n"
      "  localparam string S = \"abcdefghi\", T = \"bbcdefghi\";\n"
      "  localparam wide_t W = 100'h1_0000_0000_0000_0000;\n"
      "  int a0 [string] = '{\"abcdefghi\": 1, \"bbcdefghi\": 2};\n"
      "  int a1 [string] = '{S: 1, T: 2};\n"
      "  int a2 [string] = '{S: 1, \"abcdefghi\": 2};\n"
      "  int a3 [string] = '{\"ab\": 1, \"ab\": 2};\n"
      "  int a4 [wide_t] = '{W: 1, 100'h2_0000_0000_0000_0000: 2};\n"
      "  int a5 [wide_t] = '{W: 1, 100'h1_0000_0000_0000_0000: 2};\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(diags,
                 "duplicate index key ''h616263646566676869' in array pattern",
                 {7}, "10.9.1");
  ExpectErrorsOn(diags, "duplicate index key '24930' in array pattern", {8},
                 "10.9.1");
  ExpectErrorsOn(diags,
                 "duplicate index key ''h10000000000000000' in array pattern",
                 {10}, "10.9.1");
  ExpectNoErrorOn(diags, {5, 6, 9});
}

TEST(ArrayPatternKeyElaboration, ACastKeyIsNoTypeKey) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  typedef struct { int a; int c; } s_t;\n"
      "  s_t s0 = '{int'(1): 5, default: 0};\n"
      "  s_t s1 = '{int: 5, default: 0};\n"
      "  byte b [2];\n"
      "  int r [2];\n"
      "  int m [2][2];\n"
      "  initial begin\n"
      "    m = '{int'(0): r, int'(1): b};\n"
      "    m = '{int'(0): r, int'(1): r};\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(diags, "'int' is not a member of the struct", {3}, "10.9.2");
  ExpectErrorsOn(
      diags,
      "array item 'b' does not match the element type of the target array", {9},
      "10.9.1");
  ExpectNoErrorOn(diags, {4, 10});
}

TEST(ArrayPatternKeyElaboration, AScopesOwnLongStringsAreTwoIndexes) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  localparam string S = \"a\";\n"
      "  int x [string];\n"
      "  class C;\n"
      "    localparam string A = \"abcdefghi\";\n"
      "    localparam string B = \"bbcdefghi\";\n"
      "    int p [string] = '{A: 1, B: 2};\n"
      "    int q [string] = '{A: 1, A: 2};\n"
      "    function void go();\n"
      "      p = '{A: 1, B: 2};\n"
      "      p = '{B: 1, B: 2};\n"
      "    endfunction\n"
      "  endclass\n"
      "  initial begin\n"
      "    localparam string S = \"b\";\n"
      "    localparam string A = \"abcdefghi\";\n"
      "    localparam string B = \"bbcdefghi\";\n"
      "    x = '{S: 1, \"a\": 2};\n"
      "    x = '{S: 1, \"b\": 2};\n"
      "    x = '{A: 1, B: 2};\n"
      "    x = '{A: 1, A: 2};\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(diags, "duplicate index key 'A' in array pattern", {8, 21},
                 "10.9.1");
  ExpectErrorsOn(diags, "duplicate index key 'B' in array pattern", {11},
                 "10.9.1");
  ExpectErrorsOn(diags, "duplicate index key '98' in array pattern", {19},
                 "10.9.1");
  ExpectNoErrorOn(diags, {7, 10, 18, 20});
}

TEST(ArrayPatternKeyElaboration,
     AnIndexLeftOutOfAQueueOrDynamicArrayIsReported) {
  ElabFixture f;
  Elaborate(
      "package pk;\n"
      "  int pq [$] = '{0: 1, 2: 3};\n"
      "  parameter int PD [] = '{1: 1};\n"
      "endpackage\n"
      "class C;\n"
      "  int q [$] = '{1: 1, 2: 2};\n"
      "  int d [] = '{0: 1, 3: 2};\n"
      "  localparam int L [$] = '{0: 1, 2: 1};\n"
      "  function void go();\n"
      "    q = '{0: 1, 2: 3};\n"
      "    d = '{2: 1, 0: 2};\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  localparam int P = 2;\n"
      "  typedef int iq_t [$];\n"
      "  int q [$] = '{0: 1, P: 3};\n"
      "  int b [$:7] = '{1: 1, 2: 2};\n"
      "  int d [] = '{0: 1, 1: 2, 3: 4};\n"
      "  iq_t n = '{P: 1};\n"
      "  int qq [$][$];\n"
      "  int m [2][$];\n"
      "  C h;\n"
      "  parameter int D [] = '{0: 1, 2: 3};\n"
      "  initial begin\n"
      "    int x [$];\n"
      "    q = '{0: 1, P: 3};\n"
      "    d <= '{-1: 1, 0: 2};\n"
      "    x = '{1: 4};\n"
      "    q = iq_t'{0: 1, 2: 3};\n"
      "    qq = '{0: '{1}, 1: '{0: 1, 2: 3}};\n"
      "    qq = '{0: '{1}, 2: '{5}};\n"
      "    m = '{'{1: 2}, '{0: 3}};\n"
      "    h.q = '{0: 1, 2: 3};\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(diags, "keyed array pattern does not cover all elements",
                 {2,  3,  6,  7,  8,  10, 11, 17, 18, 19,
                  20, 24, 27, 28, 29, 30, 31, 32, 33, 34},
                 "10.9.1");
}

TEST(ArrayPatternKeyElaboration,
     AnIndexRepeatedForAQueueOrDynamicArrayIsReported) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  localparam int Z = 0;\n"
      "  typedef int iq_t [$];\n"
      "  int q [$] = '{0: 1, 0: 2};\n"
      "  int d [] = '{Z: 1, 1: 2, 0: 3};\n"
      "  int qq [$][$];\n"
      "  initial begin\n"
      "    q = '{Z: 1, 0: 2};\n"
      "    d = '{0: 1, 0: 2};\n"
      "    q = iq_t'{0: 1, Z: 2};\n"
      "    qq = '{0: '{1}, 0: '{2}};\n"
      "    qq = '{0: '{0: 1, 0: 2}};\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(diags, "duplicate index key '0' in array pattern",
                 {4, 5, 8, 9, 10, 11, 12}, "10.9.1");
}

TEST(ArrayPatternKeyElaboration,
     KeysThatNameEveryIndexOfAQueueOrDynamicArrayAreAccepted) {
  ElabFixture f;
  Elaborate(
      "package pk;\n"
      "  localparam int K = 1;\n"
      "  int pq [$] = '{K: 3, 0: 1};\n"
      "endpackage\n"
      "class C #(int N = 1);\n"
      "  int q [$] = '{N: 1, 0: 2};\n"
      "  int d [] = '{1: 1, 2: 2, 0: 3};\n"
      "  function void go();\n"
      "    q = '{0: 2, N: 1, N + 1: 4};\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  localparam int P = 2;\n"
      "  typedef int iq_t [$];\n"
      "  int q [$] = '{P: 3, 0: 1, pk::K: 2};\n"
      "  int d [] = '{0: 1};\n"
      "  int a [int] = '{5: 1, 9: 2};\n"
      "  int s [string] = '{\"x\": 1};\n"
      "  int w [*] = '{7: 1};\n"
      "  int qq [$][$];\n"
      "  int m [2][$];\n"
      "  C h;\n"
      "  initial begin\n"
      "    d = '{int'(1): 1, 0: 2};\n"
      "    q = iq_t'{1: 1, 0: 2};\n"
      "    qq = '{1: '{1: 2, 0: 1}, 0: '{5}};\n"
      "    m = '{'{1: 2, 0: 1}, '{0: 3}};\n"
      "    a = '{-1: 4, 3: 5};\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayPatternKeyElaboration, AMemberNoTypeKeyCoversIsReported) {
  ExpectReported(
      R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef logic [7:0] f_t;
  s_t m [2];
  initial begin
    m = '{int: 7};
    $display("%0d", m[0].b);
  end
endmodule
)",
      {{"keyed array pattern does not cover all elements", 6, "10.9.1"}});
  ExpectReported(
      R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef logic [7:0] f_t;
  typedef struct { int n; s_t in; } o_t;
  o_t m [2];
  o_t o;
  initial begin
    m = '{int: 7};
    o = '{int: 7};
    $display("%0d %0d", m[0].n, o.n);
  end
endmodule
)",
      {{"keyed array pattern does not cover all elements", 8, "10.9.1"},
       {"member 'in' not covered by assignment pattern", 9, "10.9.2"}});
  ExpectReported(
      R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef union { int p; int q; } u_t;
  typedef struct { u_t u; int n; } o_t;
  u_t m [2];
  o_t o;
  initial begin
    m = '{int: 5};
    o = '{int: 5};
    $display("%0d %0d", m[0].p, o.n);
  end
endmodule
)",
      {{"keyed array pattern does not cover all elements", 8, "10.9.1"},
       {"member 'u' not covered by assignment pattern", 9, "10.9.2"}});
}

TEST(ArrayPatternKeyElaboration,
     ATypeKeysValueWithAnItemTooManyForItsStructureIsReported) {
  ExpectReported(
      R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  s_t m [2][2];
  initial begin
    m = '{s_t: '{1, 4, 9}};
    $display("%0d %0d, %0d %0d", m[0][0].a, m[0][0].b, m[0][1].a, m[0][1].b);
    $display("%0d %0d, %0d %0d", m[1][0].a, m[1][0].b, m[1][1].a, m[1][1].b);
  end
endmodule
)",
      {{"positional struct pattern has 3 elements, but struct has 2 members", 5,
        "10.9.2"}});
  ExpectReported(
      R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef struct { s_t in; int n; } o_t;
  o_t m [2];
  initial begin
    m = '{s_t: '{2, 5, 9}, int: 8};
    $display("%0d", m[1].n);
  end
endmodule
)",
      {{"positional struct pattern has 3 elements, but struct has 2 members", 6,
        "10.9.2"}});
  ExpectReported(
      R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef struct { s_t in; int n; } o_t;
  o_t o;
  initial begin
    o = '{s_t: '{2, 5, 9}, int: 8};
    $display("%0d", o.n);
  end
endmodule
)",
      {{"positional struct pattern has 3 elements, but struct has 2 members", 6,
        "10.9.2"}});
}
