#include <gtest/gtest.h>

#include <algorithm>
#include <cstdint>
#include <initializer_list>
#include <string>
#include <tuple>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string TypeCallError(const char* method, const char* type) {
  return std::string("method '") + method +
         "' cannot be called through the covergroup type '" + type +
         "'; only get_coverage() can";
}

TEST(CovergroupTypeCalls, OnlyGetCoverageIsCalledThroughTheType) {
  ElabFixture f;
  ElaborateSrc(
      "covergroup ucg with function sample(bit a);\n"
      "  ua : coverpoint a;\n"
      "endgroup\n"
      "module m;\n"
      "  bit v;\n"
      "  real r;\n"
      "  covergroup gc;\n"
      "    ca : coverpoint v;\n"
      "  endgroup\n"
      "  gc g = new;\n"
      "  initial begin\n"
      "    gc::stop();\n"
      "    r = gc::get_inst_coverage();\n"
      "    gc::ca::start();\n"
      "    ucg::sample(1);\n"
      "    r = gc::get_coverage() + gc::ca::get_coverage();\n"
      "    r = ucg::get_coverage() + g.get_inst_coverage();\n"
      "  end\n"
      "endmodule\n",
      f);
  for (auto [line, method, type] :
       std::initializer_list<std::tuple<uint32_t, const char*, const char*>>{
           {12u, "stop", "gc"},
           {13u, "get_inst_coverage", "gc"},
           {14u, "start", "gc"},
           {15u, "sample", "ucg"}}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), TypeCallError(method, type),
                              line, "19.8"));
  }
  EXPECT_EQ(f.diag.ErrorCount(), 4u);
}

TEST(CovergroupTypeCalls, AModulesCovergroupTypeIsABaseOfTheScopeOperator) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  bit v;\n"
      "  real r;\n"
      "  covergroup gc;\n"
      "    ca : coverpoint v;\n"
      "  endgroup\n"
      "  gc g = new;\n"
      "  initial begin\n"
      "    r = gc::get_coverage();\n"
      "    r = gc::ca::get_coverage();\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupTypeCalls, AnImportedTypeIsCalledThroughAsTheModulesOwn) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n"
      "  covergroup pcg with function sample(bit a);\n"
      "    pa : coverpoint a;\n"
      "  endgroup\n"
      "endpackage\n"
      "class C;\n"
      "  static function void stop(); endfunction\n"
      "endclass\n"
      "module m;\n"
      "  import p::*;\n"
      "  initial begin\n"
      "    pcg::set_inst_name(\"x\");\n"
      "    C::stop();\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            TypeCallError("set_inst_name", "pcg"), 12u,
                            "19.8"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(CovergroupItemMethods, SampleOrSetInstNameOnAnItemIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  bit [1:0] a, b;\n"
      "  covergroup cg;\n"
      "    X: cross a, b;\n"
      "    cp: coverpoint a;\n"
      "  endgroup\n"
      "  cg c = new;\n"
      "  initial begin\n"
      "    c.cp.sample();\n"
      "    c.X.set_inst_name(\"n\");\n"
      "    c.sample();\n"
      "    c.cp.stop();\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "sample() is a method of a covergroup instance, "
                            "not of its coverpoint or cross 'cp'",
                            9, "19.8"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "set_inst_name() is a method of a covergroup "
                            "instance, not of its coverpoint or cross 'X'",
                            10, "19.8"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(CovergroupTypeCalls, AnItemOfTheTypeIsCalledThroughOnlyForGetCoverage) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  bit v, w;\n"
      "  real r;\n"
      "  covergroup gc;\n"
      "    ca : coverpoint v;\n"
      "    cb : coverpoint w;\n"
      "    X : cross ca, cb;\n"
      "  endgroup\n"
      "  gc g = new;\n"
      "  initial begin\n"
      "    r = gc::ca::get_inst_coverage();\n"
      "    gc::X::stop();\n"
      "    r = gc::X::get_inst_coverage();\n"
      "    r = gc::X::get_coverage() + gc::cb::get_coverage();\n"
      "  end\n"
      "endmodule\n",
      f);
  for (auto [line, method] :
       std::initializer_list<std::tuple<uint32_t, const char*>>{
           {11u, "get_inst_coverage"},
           {12u, "stop"},
           {13u, "get_inst_coverage"}}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), TypeCallError(method, "gc"),
                              line, "19.8"));
  }
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(CovergroupItemMethods, SampleOnACrossOrSetInstNameOnACoverpointIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  bit [1:0] a, b;\n"
      "  covergroup cg;\n"
      "    X: cross a, b;\n"
      "    cp: coverpoint a;\n"
      "  endgroup\n"
      "  cg c = new;\n"
      "  initial begin\n"
      "    c.X.sample();\n"
      "    c.cp.set_inst_name(\"n\");\n"
      "    c.set_inst_name(\"n\");\n"
      "    c.X.start();\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "sample() is a method of a covergroup instance, "
                            "not of its coverpoint or cross 'X'",
                            9, "19.8"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "set_inst_name() is a method of a covergroup "
                            "instance, not of its coverpoint or cross 'cp'",
                            10, "19.8"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

std::string VoidOperand(const char* method) {
  return std::string("void function '") + method +
         "' used as expression operand";
}

TEST(CoverageMethodResult, DISABLED_AVoidCoverageMethodIsNoOperand) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  bit [1:0] a, b;\n"
      "  real r;\n"
      "  int i;\n"
      "  covergroup cg;\n"
      "    X: cross a, b;\n"
      "    cp: coverpoint a;\n"
      "  endgroup\n"
      "  cg c = new;\n"
      "  initial begin\n"
      "    r = c.sample();\n"
      "    r = c.stop();\n"
      "    r = c.cp.start();\n"
      "    i = c.set_inst_name(\"x\") + 1;\n"
      "    i = 1 + c.X.stop();\n"
      "    r = c.start();\n"
      "    i = c.cp.stop() + 2;\n"
      "    r = c.X.start();\n"
      "  end\n"
      "endmodule\n",
      f);
  for (auto [line, method] :
       std::initializer_list<std::tuple<uint32_t, const char*>>{
           {11u, "sample"},
           {12u, "stop"},
           {13u, "start"},
           {14u, "set_inst_name"},
           {15u, "stop"},
           {16u, "start"},
           {17u, "stop"},
           {18u, "start"}}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), VoidOperand(method), line,
                              "13.4.1"));
  }
  EXPECT_EQ(f.diag.ErrorCount(), 8u);
}

TEST(CoverageMethodResult, AVoidCoverageMethodStandsAsAStatement) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  bit [1:0] a, b;\n"
      "  int n, m;\n"
      "  covergroup cg;\n"
      "    X: cross a, b;\n"
      "    cp: coverpoint a;\n"
      "  endgroup\n"
      "  cg c = new;\n"
      "  initial begin\n"
      "    c.sample();\n"
      "    c.stop();\n"
      "    c.cp.start();\n"
      "    c.set_inst_name(\"x\");\n"
      "    c.X.stop();\n"
      "    void'(c.get_coverage());\n"
      "    void'(c.X.get_inst_coverage(n, m));\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

struct CountsCall {
  const char* call;
  const char* method;
};

const std::string kCountsDesign =
    "module sub;\n"
    "  bit v;\n"
    "  covergroup sg;\n"
    "    s: coverpoint v;\n"
    "  endgroup\n"
    "  sg held = new;\n"
    "endmodule\n"
    "module t;\n"
    "  bit [1:0] a, b;\n"
    "  int n, m;\n"
    "  real r;\n"
    "  covergroup cg;\n"
    "    x: coverpoint a;\n"
    "    y: coverpoint b;\n"
    "    z: cross x, y;\n"
    "  endgroup\n"
    "  class K;\n"
    "    bit v;\n"
    "    cg kept;\n"
    "    covergroup inner;\n"
    "      w: coverpoint v;\n"
    "    endgroup\n"
    "    function new();\n"
    "      inner = new;\n"
    "      kept = new;\n"
    "    endfunction\n"
    "  endclass\n"
    "  cg c = new;\n"
    "  cg arr [2];\n"
    "  K k = new;\n"
    "  sub u ();\n"
    "  initial begin\n";

std::string CountsError(const char* method) {
  return std::string("method '") + method +
         "' takes either no argument or both of its counts";
}

void ExpectCountsReported(std::initializer_list<CountsCall> calls) {
  std::string source = kCountsDesign;
  auto line = static_cast<uint32_t>(std::ranges::count(source, '\n'));
  for (const CountsCall& made : calls) {
    source += std::string("    r = ") + made.call + ";\n";
  }
  ElabFixture f;
  ElaborateSrc(source + "  end\nendmodule\n", f);
  for (const CountsCall& made : calls) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), CountsError(made.method),
                              ++line, "19.8"))
        << made.call;
  }
  EXPECT_EQ(f.diag.ErrorCount(), calls.size());
}

TEST(CoverageMethodCounts, OneCountOfAnInstanceOrTypeIsError) {
  ExpectCountsReported({
      {"c.get_inst_coverage(n)", "get_inst_coverage"},
      {"c.get_inst_coverage(n, )", "get_inst_coverage"},
      {"c.get_inst_coverage(, m)", "get_inst_coverage"},
      {"c.get_coverage(n)", "get_coverage"},
      {"c.get_coverage(n, )", "get_coverage"},
      {"c.get_coverage(, m)", "get_coverage"},
      {"cg::get_coverage(n)", "get_coverage"},
      {"cg::get_coverage(n, )", "get_coverage"},
      {"cg::get_coverage(, m)", "get_coverage"},
      {"c.get_coverage(, )", "get_coverage"},
  });
}

TEST(CoverageMethodCounts, OneCountOfACoverpointOrCrossIsError) {
  ExpectCountsReported({
      {"c.x.get_inst_coverage(n)", "get_inst_coverage"},
      {"c.x.get_inst_coverage(n, )", "get_inst_coverage"},
      {"c.x.get_inst_coverage(, m)", "get_inst_coverage"},
      {"c.x.get_coverage(n)", "get_coverage"},
      {"c.z.get_inst_coverage(n)", "get_inst_coverage"},
      {"c.z.get_coverage(n, )", "get_coverage"},
      {"c.z.get_coverage(, m)", "get_coverage"},
      {"cg::x::get_coverage(n)", "get_coverage"},
      {"cg::z::get_coverage(, m)", "get_coverage"},
  });
}

TEST(CoverageMethodCounts, AThirdArgumentIsError) {
  ExpectCountsReported({
      {"c.get_inst_coverage(n, m, n)", "get_inst_coverage"},
      {"c.get_coverage(n, m, n)", "get_coverage"},
      {"cg::get_coverage(n, m, n)", "get_coverage"},
      {"c.x.get_inst_coverage(n, m, n)", "get_inst_coverage"},
      {"c.z.get_coverage(n, m, )", "get_coverage"},
  });
}

TEST(CoverageMethodCounts, OneCountOfACovergroupHeldElsewhereIsError) {
  ExpectCountsReported({
      {"k.inner.get_inst_coverage(n)", "get_inst_coverage"},
      {"k.inner.w.get_inst_coverage(n, )", "get_inst_coverage"},
      {"k.kept.get_coverage(n)", "get_coverage"},
      {"k.kept.x.get_inst_coverage(, m)", "get_inst_coverage"},
      {"arr[1].get_inst_coverage(n)", "get_inst_coverage"},
      {"arr[n].z.get_coverage(, m)", "get_coverage"},
      {"u.held.get_inst_coverage(n)", "get_inst_coverage"},
      {"u.held.s.get_coverage(n, )", "get_coverage"},
      {"1.0 + u.held.get_coverage(, m)", "get_coverage"},
  });
}

TEST(CoverageMethodCounts, OneCountIsErrorThroughEveryKindOfHandle) {
  std::string source =
      "interface ifc;\n"
      "  bit v;\n"
      "  covergroup ig;\n"
      "    s: coverpoint v;\n"
      "  endgroup\n"
      "  ig ic = new;\n"
      "endinterface\n"
      "module t;\n"
      "  bit v;\n"
      "  int n, m;\n"
      "  real r;\n"
      "  covergroup cg;\n"
      "    s: coverpoint v;\n"
      "  endgroup\n"
      "  typedef struct { cg held; } S;\n"
      "  class K;\n"
      "    cg kept;\n"
      "    function void own();\n"
      "      r = this.kept.get_coverage(n, m);\n"
      "      r = this.kept.get_coverage(n);\n"
      "    endfunction\n"
      "  endclass\n"
      "  class D extends K;\n"
      "    function void up();\n"
      "      r = super.kept.get_coverage(n, m);\n"
      "      r = super.kept.get_coverage(n);\n"
      "    endfunction\n"
      "  endclass\n"
      "  cg q[$];\n"
      "  cg aa[string];\n"
      "  cg dyn[];\n"
      "  K ks[2];\n"
      "  S s;\n"
      "  ifc i0 ();\n"
      "  virtual ifc vif = i0;\n"
      "  if (1) begin : g\n"
      "    cg gc = new;\n"
      "  end\n"
      "  initial begin\n";
  std::vector<uint32_t> wrong = {20u, 26u};
  auto line = static_cast<uint32_t>(std::ranges::count(source, '\n'));
  for (const char* on : {"q[0]", "aa[\"x\"]", "dyn[n].s", "ks[1].kept",
                         "s.held", "i0.ic", "vif.ic.s", "g.gc"}) {
    const std::string kCall = std::string("    r = ") + on + ".get_coverage(n";
    source += kCall + ", m);\n";
    source += kCall + ");\n";
    line += 2;
    wrong.push_back(line);
  }
  ElabFixture f;
  ElaborateSrc(source + "  end\nendmodule\n", f);
  for (const uint32_t kAt : wrong) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), CountsError("get_coverage"),
                              kAt, "19.8"));
  }
  EXPECT_EQ(f.diag.ErrorCount(), wrong.size());
}

TEST(CoverageMethodCounts, NoCountOrBothAreTaken) {
  ElabFixture f;
  std::string source = kCountsDesign;
  for (const char* on :
       {"c.get_inst_coverage", "c.get_coverage", "cg::get_coverage",
        "c.x.get_inst_coverage", "c.z.get_coverage", "cg::x::get_coverage",
        "cg::z::get_coverage", "k.inner.get_inst_coverage",
        "k.inner.w.get_inst_coverage", "k.kept.get_coverage",
        "arr[1].get_inst_coverage", "u.held.get_inst_coverage",
        "u.held.s.get_coverage"}) {
    source += std::string("    r = ") + on + "();\n";
    source += std::string("    r = ") + on + "(n, m);\n";
  }
  ElaborateSrc(source + "  end\nendmodule\n", f);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CoverageMethodCounts, OneCountIsErrorWhereverTheCallStands) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n"
      "  covergroup pg with function sample(bit v);\n"
      "    s: coverpoint v;\n"
      "  endgroup\n"
      "  function automatic real in_package(int n);\n"
      "    return pg::get_coverage(n);\n"
      "  endfunction\n"
      "endpackage\n"
      "class C #(type T = int);\n"
      "  bit v;\n"
      "  T n, m;\n"
      "  covergroup inner;\n"
      "    w: coverpoint v;\n"
      "  endgroup\n"
      "  function new();\n"
      "    inner = new;\n"
      "  endfunction\n"
      "  function real in_method();\n"
      "    if (inner.get_inst_coverage(n) > 1.0) return 0.0;\n"
      "    return inner.get_inst_coverage(n, m);\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  import p::*;\n"
      "  int n, m;\n"
      "  real w;\n"
      "  assign w = pg::get_coverage(, );\n"
      "  C #(int) o = new;\n"
      "  if (1) begin : g\n"
      "    pg c = new;\n"
      "    initial begin\n"
      "      pg local_one;\n"
      "      local_one = new;\n"
      "      void'(c.get_coverage(n));\n"
      "      c.get_inst_coverage(, m);\n"
      "      void'(local_one.s.get_inst_coverage(n));\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      f);
  for (auto [line, method] :
       std::initializer_list<std::tuple<uint32_t, const char*>>{
           {6u, "get_coverage"},
           {19u, "get_inst_coverage"},
           {27u, "get_coverage"},
           {34u, "get_coverage"},
           {35u, "get_inst_coverage"},
           {36u, "get_inst_coverage"}}) {
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(), CountsError(method), line, "19.8"));
  }
  EXPECT_EQ(f.diag.ErrorCount(), 6u);
}

}  // namespace
