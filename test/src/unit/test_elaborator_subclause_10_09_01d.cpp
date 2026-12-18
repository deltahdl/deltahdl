#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "common/diagnostic.h"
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
    "module t (input int k, output int o [2]);\n"
    "  initial o = '{ITEMS};\nendmodule\n",
    "module t;\n  typedef enum {g_a_b} e_t;\n  if (1) begin : g_a\n"
    "    int b [2];\n  end\n  initial g_a.b = '{ITEMS};\nendmodule\n",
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
    "module t;\n  class D;\n    int q [2];\n    function void f();\n"
    "      this.q = '{ITEMS};\n    endfunction\n  endclass\nendmodule\n",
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

}  // namespace
