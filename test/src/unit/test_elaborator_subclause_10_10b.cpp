#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>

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

TEST(UnpackedArrayConcatElaboration,
     AQueueOfArraysInASelectedGenerateBlockAdmitsUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  parameter P = 1;\n"
      "  int n;\n"
      "  var type(n + n) c2 [$][2];\n"
      "  if (P == 0) begin : g\n"
      "    int gq [$];\n"
      "  end else begin : g\n"
      "    int gq [$][2];\n"
      "  end\n"
      "  case (P)\n"
      "    0: begin : c\n"
      "      int cq [$];\n"
      "    end\n"
      "    default: begin : c\n"
      "      int cq [$][2];\n"
      "    end\n"
      "  endcase\n"
      "  for (genvar i = 0; i < 2; i++) begin : gl\n"
      "    int lq [$][2];\n"
      "    if (1) begin : inner\n"
      "      int iq [$][2];\n"
      "    end\n"
      "  end\n"
      "  if (1) begin : outer\n"
      "    if (1) begin : nested\n"
      "      int nq [$][2];\n"
      "    end\n"
      "  end\n"
      "  initial begin\n"
      "    g.gq.push_back({1, 2});\n"
      "    c.cq.push_back({1, 2});\n"
      "    gl[0].lq.push_back({1, 2});\n"
      "    gl[P].lq.push_front({1, 2});\n"
      "    gl[1'b1].lq.insert(0, {1, 2});\n"
      "    gl[1].inner.iq.push_back({1, 2});\n"
      "    outer.nested.nq.push_back({1, 2});\n"
      "    m.g.gq.push_back({1, 2});\n"
      "    c2.push_back({1, 2});\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors) << ErrorsOf(f.diag.Diagnostics());
}

TEST(UnpackedArrayConcatElaboration,
     AQueueOfArraysInAnotherInstancesGenerateBlockAdmitsUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module v;\n"
      "  if (1) begin : vg\n"
      "    int vgq [$][2];\n"
      "  end\n"
      "endmodule\n"
      "module m;\n"
      "  v vi();\n"
      "  v va [2] ();\n"
      "  if (1) begin : outer\n"
      "    v ov();\n"
      "  end\n"
      "  initial begin\n"
      "    vi.vg.vgq.push_back({1, 2});\n"
      "    va[1].vg.vgq.push_back({1, 2});\n"
      "    outer.ov.vg.vgq.push_back({1, 2});\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors) << ErrorsOf(f.diag.Diagnostics());
}

TEST(UnpackedArrayConcatElaboration,
     AStaticQueueOfArraysNamedThroughAClassChainAdmitsUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "package p;\n"
      "  class C;\n"
      "    static int sq [$][2];\n"
      "    class N;\n"
      "      static int nq [$][2];\n"
      "    endclass\n"
      "  endclass\n"
      "endpackage\n"
      "class O;\n"
      "  class N;\n"
      "    static int sq [$][2];\n"
      "  endclass\n"
      "endclass\n"
      "module m;\n"
      "  class MO;\n"
      "    class MN;\n"
      "      static int mq [$][2];\n"
      "    endclass\n"
      "  endclass\n"
      "  initial begin\n"
      "    p::C::sq.push_back({1, 2});\n"
      "    p::C::N::nq.push_back({1, 2});\n"
      "    O::N::sq.push_back({1, 2});\n"
      "    MO::MN::mq.push_back({1, 2});\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors) << ErrorsOf(f.diag.Diagnostics());
}

TEST(UnpackedArrayConcatElaboration,
     AQueueOfArraysHeldByAHandleOfAnyTypeAdmitsUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "package p;\n"
      "  class C;\n"
      "    int cq [$][2];\n"
      "  endclass\n"
      "endpackage\n"
      "class O;\n"
      "  class N;\n"
      "    int nq [$][2];\n"
      "  endclass\n"
      "endclass\n"
      "class D;\n"
      "  int dq [$][2];\n"
      "endclass\n"
      "typedef D dh_t;\n"
      "module m #(parameter type HT = D);\n"
      "  class MO;\n"
      "    class MN;\n"
      "      int mq [$][2];\n"
      "    endclass\n"
      "  endclass\n"
      "  parameter type BT = D;\n"
      "  dh_t h2;\n"
      "  HT h3;\n"
      "  BT h5;\n"
      "  p::C pc;\n"
      "  O::N on;\n"
      "  MO::MN mn;\n"
      "  D h1;\n"
      "  var type(h1) h4;\n"
      "  initial begin\n"
      "    D bh;\n"
      "    bh.dq.push_back({1, 2});\n"
      "    h2.dq.push_back({1, 2});\n"
      "    h3.dq.push_back({1, 2});\n"
      "    h5.dq.push_back({1, 2});\n"
      "    pc.cq.push_back({1, 2});\n"
      "    on.nq.push_back({1, 2});\n"
      "    mn.mq.push_back({1, 2});\n"
      "    h4.dq.push_back({1, 2});\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors) << ErrorsOf(f.diag.Diagnostics());
}

TEST(UnpackedArrayConcatElaboration,
     AQueueOfArraysReachedThroughNestedMembersAdmitsUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "class D;\n"
      "  int dq [$][2];\n"
      "endclass\n"
      "module m;\n"
      "  typedef struct { int k; int tq [$][2]; } in_t;\n"
      "  typedef struct {\n"
      "    in_t t;\n"
      "    D h;\n"
      "    struct { int k; int iq [$][2]; } u;\n"
      "  } out_t;\n"
      "  out_t s;\n"
      "  out_t sa [2];\n"
      "  var type(s) s2;\n"
      "  struct { int k; struct { int k; int jq [$][2]; } v; } w;\n"
      "  var type(w) w2;\n"
      "  initial begin\n"
      "    s.t.tq.push_back({1, 2});\n"
      "    s.h.dq.push_back({1, 2});\n"
      "    s.u.iq.push_back({1, 2});\n"
      "    sa[1].t.tq.push_front({1, 2});\n"
      "    s2.t.tq.push_back({1, 2});\n"
      "    w.v.jq.push_back({1, 2});\n"
      "    w2.v.jq.push_back({1, 2});\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors) << ErrorsOf(f.diag.Diagnostics());
}

TEST(UnpackedArrayConcatElaboration,
     AQueueOfArraysTypedByAReferenceOrSelectAdmitsUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "package p;\n"
      "  typedef int qa_t [$][2];\n"
      "endpackage\n"
      "module m;\n"
      "  typedef int row_t [2];\n"
      "  int oq [$][2];\n"
      "  var type(oq) q2;\n"
      "  var type(oq) q3 [2];\n"
      "  var type(q2) q4;\n"
      "  row_t rows [3];\n"
      "  var type(rows[0]) q6 [$];\n"
      "  int qq [3][$][2];\n"
      "  int qqq [$][$][2];\n"
      "  p::qa_t pq2;\n"
      "  initial begin\n"
      "    q2.push_back({1, 2});\n"
      "    q3[0].push_back({1, 2});\n"
      "    q4.push_back({1, 2});\n"
      "    q6.push_back({1, 2});\n"
      "    qq[1].push_back({1, 2});\n"
      "    qqq[0].push_back({1, 2});\n"
      "    pq2.push_back({1, 2});\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors) << ErrorsOf(f.diag.Diagnostics());
}

TEST(UnpackedArrayConcatElaboration,
     AQueueOfArraysTypedByATypeParameterAdmitsUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "typedef int row_t [2];\n"
      "typedef int qa_t [$][2];\n"
      "typedef row_t qr_t [$];\n"
      "module tp #(parameter type QT = qa_t, parameter type ET = row_t);\n"
      "  QT q;\n"
      "  ET e [$];\n"
      "  initial begin\n"
      "    q.push_back({1, 2});\n"
      "    e.push_back({1, 2});\n"
      "  end\n"
      "endmodule\n"
      "module top;\n"
      "  tp a();\n"
      "  tp #(.QT(qr_t), .ET(row_t)) b();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors) << ErrorsOf(f.diag.Diagnostics());
}

TEST(UnpackedArrayConcatElaboration,
     AQueueOfNonArraysTypedByATypeParameterRejectsUnsizedItems) {
  const std::string kSrc =
      "typedef int iq_t [$];\n"
      "module tp #(parameter type QT = iq_t, parameter type ET = int);\n"
      "  QT q;\n"
      "  ET e [$];\n"
      "  initial begin\n"
      "    q.push_back({5, 6});\n"
      "    e.push_back({5, 6});\n"
      "  end\n"
      "endmodule\n"
      "module top;\n"
      "  tp a();\n"
      "  tp #(.QT(iq_t), .ET(byte)) b();\n"
      "endmodule\n";
  ElabFixture f;
  ElaborateSrc(kSrc, f);
  const auto& diags = f.diag.Diagnostics();
  for (uint32_t line : LinesHolding(kSrc, "{5, 6}")) {
    EXPECT_TRUE(ReportedError(diags,
                              "unsized constant is not allowed in a "
                              "concatenation",
                              line, "11.4.12"))
        << line;
  }
}

TEST(UnpackedArrayConcatElaboration,
     AQueueOfNonArraysReachedThroughABlockChainOrTypeRejectsUnsizedItems) {
  const std::string kSrc =
      "package p;\n"
      "  class C;\n"
      "    static int sq [$];\n"
      "    int cq [$];\n"
      "    class N;\n"
      "      static int nq [$];\n"
      "    endclass\n"
      "  endclass\n"
      "  typedef int q_t [$];\n"
      "endpackage\n"
      "class O;\n"
      "  class N;\n"
      "    static int sq [$];\n"
      "  endclass\n"
      "endclass\n"
      "class D;\n"
      "  int dq [$];\n"
      "endclass\n"
      "typedef D dh_t;\n"
      "module v;\n"
      "  if (1) begin : vg\n"
      "    int vgq [$];\n"
      "  end\n"
      "endmodule\n"
      "module m;\n"
      "  parameter P = 0;\n"
      "  int k;\n"
      "  if (P == 0) begin : g\n"
      "    int gq [$];\n"
      "  end else begin : g\n"
      "    int gq [$][2];\n"
      "  end\n"
      "  for (genvar i = 0; i < 2; i++) begin : gl\n"
      "    int lq [$];\n"
      "    if (1) begin : inner\n"
      "      int iq [$][2];\n"
      "    end\n"
      "  end\n"
      "  typedef struct { int k; int tq [$]; } in_t;\n"
      "  typedef struct { in_t t; D h; } out_t;\n"
      "  out_t s;\n"
      "  var type(s) s2;\n"
      "  int oq [$];\n"
      "  var type(oq) q2;\n"
      "  int qq [3][$];\n"
      "  dh_t h2;\n"
      "  p::C pc;\n"
      "  p::q_t pq2;\n"
      "  v vi();\n"
      "  initial begin\n"
      "    D bh;\n"
      "    g.gq.push_back({5, 6});\n"
      "    gl[1].lq.push_back({5, 6});\n"
      "    vi.vg.vgq.push_back({5, 6});\n"
      "    s.t.tq.push_back({5, 6});\n"
      "    s.h.dq.push_back({5, 6});\n"
      "    s2.t.tq.push_back({5, 6});\n"
      "    q2.push_back({5, 6});\n"
      "    qq[0].push_back({5, 6});\n"
      "    bh.dq.push_back({5, 6});\n"
      "    h2.dq.push_back({5, 6});\n"
      "    pc.cq.push_back({5, 6});\n"
      "    pq2.push_back({5, 6});\n"
      "    p::C::sq.push_back({5, 6});\n"
      "    p::C::N::nq.push_back({5, 6});\n"
      "    O::N::sq.push_back({5, 6});\n"
      "    gl[k].lq.push_back({7, 8});\n"
      "    gl[k].inner.iq.push_back({7, 8});\n"
      "  end\n"
      "endmodule\n";
  ElabFixture f;
  ElaborateSrc(kSrc, f);
  const auto& diags = f.diag.Diagnostics();
  for (uint32_t line : LinesHolding(kSrc, "{5, 6}")) {
    EXPECT_TRUE(ReportedError(diags,
                              "unsized constant is not allowed in a "
                              "concatenation",
                              line, "11.4.12"))
        << line;
  }
  for (uint32_t line : LinesHolding(kSrc, "{7, 8}")) {
    EXPECT_TRUE(ErrorOnLine(diags, line)) << line;
  }
}

constexpr std::string_view kReferencesToAQueue =
    "typedef type(oq) qt;\n"
    "  localparam type LT = type(oq);\n"
    "  var type(oq) direct;\n"
    "  var type(direct) chained;\n"
    "  var type(oq) rows [2];\n"
    "  var type(elem) own [$];\n"
    "  qt named;\n"
    "  qt named_rows [2];\n"
    "  LT param_typed;\n"
    "  task tk(input var type(oq) formal);\n"
    "    formal.push_back({@});\n"
    "  endtask\n"
    "  class C;\n"
    "    var type(oq) prop;\n"
    "    function void f();\n"
    "      prop.push_back({@});\n"
    "    endfunction\n"
    "  endclass\n"
    "  initial begin\n"
    "    var type(oq) local_direct;\n"
    "    qt local_named;\n"
    "    LT local_param_typed;\n"
    "    direct.push_back({@});\n"
    "    chained.push_back({@});\n"
    "    rows[1].push_back({@});\n"
    "    own.push_back({@});\n"
    "    named.push_back({@});\n"
    "    named_rows[1].push_back({@});\n"
    "    param_typed.push_back({@});\n"
    "    local_direct.push_back({@});\n"
    "    local_named.push_back({@});\n"
    "    local_param_typed.push_back({@});\n"
    "  end\n"
    "endmodule\n";

std::string PushedThroughEachReference(std::string_view declarations) {
  std::string src = "module m;\n" + std::string(declarations) + "  " +
                    std::string(kReferencesToAQueue);
  for (std::size_t at = src.find('@'); at != std::string::npos;
       at = src.find('@', at))
    src.replace(at, 1, "5, 6");
  return src;
}

TEST(UnpackedArrayConcatElaboration,
     AQueueOfArraysTypedByEachReferenceAdmitsUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      PushedThroughEachReference("  int oq [$][2];\n  int elem [2];\n"), f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors) << ErrorsOf(f.diag.Diagnostics());
}

TEST(UnpackedArrayConcatElaboration,
     AQueueOfNonArraysTypedByEachReferenceRejectsUnsizedItems) {
  const std::string kSrc =
      PushedThroughEachReference("  int oq [$];\n  int elem;\n");
  ElabFixture f;
  ElaborateSrc(kSrc, f);
  for (uint32_t line : LinesHolding(kSrc, "{5, 6}")) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "unsized constant is not allowed in a "
                              "concatenation",
                              line, "11.4.12"))
        << line;
  }
}

std::string PushedInAUnitAndAPackage(std::string_view element_dim) {
  const std::string kQueues =
      "  typedef int row_t [2];\n"
      "  int wn [$]" +
      std::string(element_dim) +
      ";\n"
      "  var type(wn) ws;\n"
      "  typedef type(wn) wt;\n"
      "  wt wv;\n"
      "  row_t rn [$];\n"
      "  var type(rn) rs;\n"
      "  function void f();\n"
      "    ws.push_back({5, 6});\n"
      "    wv.push_back({5, 6});\n"
      "    rs.push_back({1, 2});\n"
      "  endfunction\n";
  return kQueues + "package p;\n" + kQueues +
         "endpackage\n"
         "module m;\n"
         "endmodule\n";
}

TEST(UnpackedArrayConcatElaboration,
     AQueueOfArraysTypedByAReferenceOutsideAModuleAdmitsUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(PushedInAUnitAndAPackage("[2]"), f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors) << ErrorsOf(f.diag.Diagnostics());
}

TEST(UnpackedArrayConcatElaboration,
     AQueueOfNonArraysTypedByAReferenceOutsideAModuleRejectsUnsizedItems) {
  const std::string kSrc = PushedInAUnitAndAPackage("");
  ElabFixture f;
  ElaborateSrc(kSrc, f);
  const auto& diags = f.diag.Diagnostics();
  for (uint32_t line : LinesHolding(kSrc, "{5, 6}")) {
    EXPECT_TRUE(ReportedError(diags,
                              "unsized constant is not allowed in a "
                              "concatenation",
                              line, "11.4.12"))
        << line;
  }
  for (uint32_t line : LinesHolding(kSrc, "{1, 2}"))
    EXPECT_FALSE(ErrorOnLine(diags, line)) << line;
}

TEST(UnpackedArrayConcatElaboration,
     EmptyConcatToASelectOrMemberThatIsNoArrayIsError) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n"
      "  logic [7:0] pv;\n"
      "  int pq [$];\n"
      "endpackage\n"
      "module u;\n"
      "  logic [7:0] uv;\n"
      "  int uq [$];\n"
      "endmodule\n"
      "class C;\n"
      "  int i;\n"
      "  int q [$];\n"
      "endclass\n"
      "module t;\n"
      "  logic [7:0] v;\n"
      "  int m [2][$];\n"
      "  struct {int f; int d [$];} s;\n"
      "  C c;\n"
      "  u inst();\n"
      "  initial begin\n"
      "    v[3:0] = {};\n"
      "    v[3:0] <= {};\n"
      "    v[1] = {};\n"
      "    s.f = {};\n"
      "    c.i = {};\n"
      "    p::pv = {};\n"
      "    inst.uv = {};\n"
      "    m[0] = {};\n"
      "    s.d = {};\n"
      "    c.q = {};\n"
      "    p::pq = {};\n"
      "    inst.uq = {};\n"
      "  end\n"
      "endmodule\n",
      f);
  constexpr std::string_view kMessage =
      "an empty concatenation, {}, is assigned only to an unpacked array";
  for (const int kLine : {20, 21, 22, 23, 24, 25, 26}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, kLine, "10.10"))
        << kLine;
  }
  for (const int kLine : {27, 28, 29, 30, 31}) {
    EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), kMessage, kLine, "10.10"))
        << kLine;
  }
}

TEST(UnpackedArrayConcatElaboration,
     AClassPropertyQueueOfATypedefRowAdmitsUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef int row_t [2];\n"
      "  typedef row_t qr_t [$];\n"
      "  class C;\n"
      "    qr_t cq;\n"
      "    function void put();\n"
      "      cq.push_back({1, 2});\n"
      "    endfunction\n"
      "  endclass\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors) << ErrorsOf(f.diag.Diagnostics());
}

TEST(UnpackedArrayConcatElaboration,
     AnArrayPropertyThroughSixteenClassTypedefsAdmitsUnsizedItems) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  class C;\n"
      "    int arr [2];\n"
      "  endclass\n"
      "  typedef C c1;\n"
      "  typedef c1 c2;\n"
      "  typedef c2 c3;\n"
      "  typedef c3 c4;\n"
      "  typedef c4 c5;\n"
      "  typedef c5 c6;\n"
      "  typedef c6 c7;\n"
      "  typedef c7 c8;\n"
      "  typedef c8 c9;\n"
      "  typedef c9 c10;\n"
      "  typedef c10 c11;\n"
      "  typedef c11 c12;\n"
      "  typedef c12 c13;\n"
      "  typedef c13 c14;\n"
      "  typedef c14 c15;\n"
      "  typedef c15 c16;\n"
      "  initial begin\n"
      "    c16 h;\n"
      "    h.arr = {1, 2};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors) << ErrorsOf(f.diag.Diagnostics());
}

TEST(UnpackedArrayConcatElaboration,
     AnIntMemberOfANamedBlockElementWithAVariableIndexRejectsUnsizedItems) {
  ElabFixture accepted;
  ElaborateSrc(
      "module m;\n"
      "  typedef struct { int v; int w; } s_t;\n"
      "  initial begin : blk\n"
      "    s_t sa [2][2];\n"
      "  end\n"
      "  initial begin\n"
      "    int i;\n"
      "    blk.sa[i][0].v = {16'd5, 16'd6};\n"
      "  end\n"
      "endmodule\n",
      accepted);
  EXPECT_FALSE(accepted.has_errors) << ErrorsOf(accepted.diag.Diagnostics());
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef struct { int v; int w; } s_t;\n"
      "  initial begin : blk\n"
      "    s_t sa [2][2];\n"
      "  end\n"
      "  initial begin\n"
      "    int i;\n"
      "    blk.sa[i][0].v = {5, 6};\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unsized constant is not allowed in a "
                            "concatenation",
                            8, "11.4.12"));
}

}  // namespace
