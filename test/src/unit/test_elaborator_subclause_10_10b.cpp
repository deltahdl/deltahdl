#include <gtest/gtest.h>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(UnpackedArrayConcatElaboration,
     AQueueOfArraysNamedThroughAnyScopeAdmitsUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "package p;\n"
      "  int pq [$][2];\n"
      "  int pr [$][2];\n"
      "endpackage\n"
      "package r;\n"
      "  int rq [$][2];\n"
      "  int rz;\n"
      "endpackage\n"
      "package z;\n"
      "  int zq;\n"
      "endpackage\n"
      "int cq [$][2];\n"
      "typedef int cqa_t [$][2];\n"
      "import r::rq;\n"
      "class B;\n"
      "  int bq [$][2];\n"
      "endclass\n"
      "class D extends B;\n"
      "  static int sq [$][2];\n"
      "  function void f(); endfunction\n"
      "  int dq [$][2];\n"
      "endclass\n"
      "interface ifc;\n"
      "  int iq [$][2];\n"
      "endinterface\n"
      "module v;\n"
      "  int vq [$][2];\n"
      "endmodule\n"
      "module u;\n"
      "  int uq [$][2];\n"
      "  v vi();\n"
      "endmodule\n"
      "module n(ifc ip);\n"
      "  virtual ifc vif;\n"
      "  initial begin\n"
      "    ip.iq.push_back({1, 2});\n"
      "    vif.iq.push_back({1, 2});\n"
      "  end\n"
      "endmodule\n"
      "module m(output int oq [$][2]);\n"
      "  import p::*;\n"
      "  import z::*;\n"
      "  import r::rz;\n"
      "  typedef int row_t [2];\n"
      "  typedef int qa_t [$][2];\n"
      "  typedef row_t qr_t [$];\n"
      "  qa_t tq;\n"
      "  qr_t trq;\n"
      "  cqa_t ctq;\n"
      "  struct { int k; int mq [$][2]; } s;\n"
      "  struct { int k; int mq [$][2]; } sa [2];\n"
      "  D h;\n"
      "  ifc i();\n"
      "  n nn(.ip(i));\n"
      "  u ui();\n"
      "  initial begin\n"
      "    oq.push_back({1, 2});\n"
      "    pq.push_back({1, 2});\n"
      "    rq.push_back({1, 2});\n"
      "    cq.push_back({1, 2});\n"
      "    $unit::cq.push_front({1, 2});\n"
      "    p::pr.push_back({1, 2});\n"
      "    D::sq.push_back({1, 2});\n"
      "    h.dq.push_back({1, 2});\n"
      "    h.bq.insert(0, {1, 2});\n"
      "    s.mq.push_back({1, 2});\n"
      "    sa[1].mq.push_back({1, 2});\n"
      "    ui.uq.push_back({1, 2});\n"
      "    ui.vi.vq.push_back({1, 2});\n"
      "    tq.push_back({1, 2});\n"
      "    trq.push_front({1, 2});\n"
      "    ctq.insert(0, {1, 2});\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedArrayConcatElaboration,
     AQueueOfNonArraysNamedThroughAnyScopeRejectsUnsizedItems) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n"
      "  int pq [$];\n"
      "  function automatic int pf(int a); return a; endfunction\n"
      "endpackage\n"
      "int cq [$];\n"
      "class C;\n"
      "  static int sq [$];\n"
      "  int hq [$];\n"
      "endclass\n"
      "module u;\n"
      "  int uq [$];\n"
      "endmodule\n"
      "module m(output int oq [$]);\n"
      "  import p::*;\n"
      "  int fa [2];\n"
      "  string str;\n"
      "  int n;\n"
      "  int cq [$][2];\n"
      "  struct { int mq [$]; } s;\n"
      "  struct { int mq [$]; } sa [2];\n"
      "  C h;\n"
      "  u ui();\n"
      "  if (1) begin : g\n"
      "    int gq [$];\n"
      "  end\n"
      "  initial begin\n"
      "    oq.push_back({5, 6});\n"
      "    pq.push_back({5, 6});\n"
      "    $unit::cq.push_back({5, 6});\n"
      "    p::pq.push_back({5, 6});\n"
      "    C::sq.push_back({5, 6});\n"
      "    h.hq.push_back({5, 6});\n"
      "    s.mq.push_back({5, 6});\n"
      "    sa[0].mq.push_back({5, 6});\n"
      "    ui.uq.push_back({5, 6});\n"
      "    g.gq.push_back({5, 6});\n"
      "    n = fa.sum() + str.len() + p::pf(1);\n"
      "    cq.push_back({5, 6});\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(diags, "unsized constant is not allowed in a concatenation",
                 {27, 28, 29, 30, 31, 32, 33, 34, 35, 36}, "11.4.12");
  ExpectNoErrorOn(diags, {37, 38});
}

}  // namespace
