#include <gtest/gtest.h>

#include <array>
#include <cstddef>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_simulator.h"

using namespace delta;

namespace {

constexpr std::string_view kNamedType = "  typedef logic signed [3:0] n_t;\n";

constexpr std::string_view kElementArrays =
    "  logic [1:0][3:0] q [$];\n"
    "  logic [1:0][3:0] d [];\n"
    "  logic [1:0][3:0] aa [int];\n"
    "  logic [1:0][3:0] a [2];\n"
    "  logic [0:7] rq [$];\n"
    "  logic [0:7] rd [];\n"
    "  logic [0:7] ra [string];\n";

constexpr std::string_view kSignedArray = "  n_t [1:0] sq [$];\n";

constexpr std::string_view kElementBody =
    "    q.push_back(8'hB4);\n"
    "    d = new[1];\n"
    "    d[0] = 8'hB4;\n"
    "    aa[5] = 8'hB4;\n"
    "    a[1] = 8'hB4;\n"
    "    rq.push_back(8'h1F);\n"
    "    rd = new[1];\n"
    "    rd[0] = 8'h1F;\n"
    "    ra[\"k\"] = 8'h1F;\n"
    "    s = {$sformatf(\"%h %b %b %h %b %b\", q[0][1], q[0][1][3:2],\n"
    "                   q[0][1][0], d[0][1], d[0][1][3:2], d[0][1][0]),\n"
    "         $sformatf(\" %h %b %b %h %b %b\", aa[5][1], aa[5][1][3:2],\n"
    "                   aa[5][1][0], a[1][1], a[1][1][3:2], a[1][1][0]),\n"
    "         $sformatf(\" %b%b%b %b%b%b %b%b%b\", rq[0][0], rq[0][3],\n"
    "                   rq[0][7], rd[0][0], rd[0][3], rd[0][7], ra[\"k\"][0],\n"
    "                   ra[\"k\"][3], ra[\"k\"][7]),\n"
    "         $sformatf(\" %b %b %b\", rq[0][0:3], rd[0][0:3],\n"
    "                   ra[\"k\"][0:3])};\n"
    "    q[0][1] = 4'h5;\n"
    "    q[0][0][3:2] = 2'b11;\n"
    "    q[0][1][0] = 1'b0;\n"
    "    d[0][1] = 4'h5;\n"
    "    d[0][0][3:2] = 2'b11;\n"
    "    d[0][1][0] = 1'b0;\n"
    "    aa[5][1] = 4'h5;\n"
    "    aa[5][0][3:2] = 2'b11;\n"
    "    aa[5][1][0] = 1'b0;\n"
    "    a[1][1] = 4'h5;\n"
    "    a[1][0][3:2] = 2'b11;\n"
    "    a[1][1][0] = 1'b0;\n"
    "    rq[0][0] = 1'b1;\n"
    "    rq[0][7] = 1'b0;\n"
    "    rd[0][0] = 1'b1;\n"
    "    rd[0][7] = 1'b0;\n"
    "    ra[\"k\"][0] = 1'b1;\n"
    "    ra[\"k\"][7] = 1'b0;\n"
    "    s = {s, $sformatf(\" %h %h %h %h %h %h %h\", q[0], d[0], aa[5],\n"
    "                      a[1], rq[0], rd[0], ra[\"k\"])};\n";

constexpr std::string_view kSignedBody =
    "    sq.push_back(8'hC3);\n"
    "    s = {s, $sformatf(\" %0d %0d\", sq[0][1], sq[0][0])};\n";

constexpr std::string_view kElementPrinted =
    "b 10 1 b 10 1 b 10 1 b 10 1 011 011 011 0001 0001 0001 4c 4c 4c 4c 9e "
    "9e 9e";

std::vector<std::string> ElementSelectPlaces() {
  const std::string kArrays =
      std::string(kElementArrays) + std::string(kSignedArray);
  const std::string kDecls = std::string(kNamedType) + kArrays;
  const std::string kBody =
      std::string(kElementBody) + std::string(kSignedBody);
  const std::string kRun = "  function string run();\n    string s;\n" + kBody +
                           "    return s;\n  endfunction\n";
  const std::string kShow = "  initial $display(\"%s\", run());\n";
  return {
      "module m;\n" + kDecls + kRun + kShow + "endmodule\n",
      "package pk;\n" + kDecls + "endpackage\nmodule m;\n  import pk::*;\n" +
          kRun + kShow + "endmodule\n",
      kDecls + "module m;\n" + kRun + kShow + "endmodule\n",
      "module m;\n  function automatic string run();\n" + kDecls +
          "    string s;\n" + kBody + "    return s;\n  endfunction\n" + kShow +
          "endmodule\n",
      "module m;\n  task automatic t(output string s);\n" + kDecls + kBody +
          "  endtask\n  initial begin\n    string s;\n    t(s);\n"
          "    $display(\"%s\", s);\n  end\nendmodule\n",
      "module m;\n  typedef logic signed [3:0] n_t;\n"
      "  function automatic string g(logic [1:0][3:0] q [$],\n"
      "      logic [1:0][3:0] d [], logic [1:0][3:0] aa [int],\n"
      "      logic [1:0][3:0] a [2], logic [0:7] rq [$], logic [0:7] rd [],\n"
      "      logic [0:7] ra [string], n_t [1:0] sq [$]);\n"
      "    string s;\n" +
          kBody + "    return s;\n  endfunction\n" + kArrays +
          "  initial $display(\"%s\", g(q, d, aa, a, rq, rd, ra, sq));\n"
          "endmodule\n",
  };
}

TEST(VariableSizeElementSelectSim, SelectsWithinAnElementUseItsPackedDims) {
  for (const std::string& src : ElementSelectPlaces()) {
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f), std::string(kElementPrinted) + " -4 3\n")
        << src;
    EXPECT_FALSE(f.has_errors) << src;
  }
}

constexpr std::string_view kElementParams =
    "  typedef logic signed [3:0] n_t;\n"
    "  parameter logic [1:0][3:0] PQ [$] = '{8'hB4};\n"
    "  parameter logic [1:0][3:0] PD [] = '{8'hB4};\n"
    "  parameter logic [1:0][3:0] PA [int] = '{5: 8'hB4};\n"
    "  parameter logic [1:0][3:0] PF [2] = '{8'h00, 8'hB4};\n"
    "  parameter logic [0:7] PR [$] = '{8'h1F};\n"
    "  parameter logic [0:7] PRD [] = '{8'h1F};\n"
    "  parameter logic [0:7] PRA [string] = '{\"k\": 8'h1F};\n"
    "  parameter n_t [1:0] PS [$] = '{8'hC3};\n";

std::string ElementParamReads(std::string_view p) {
  return std::format(
      "  initial begin\n"
      "    $display(\"%h %b %b %h %b %b %h %b %b %h %b %b\",\n"
      "        {0}PQ[0][1], {0}PQ[0][1][3:2], {0}PQ[0][1][0], {0}PD[0][1],\n"
      "        {0}PD[0][1][3:2], {0}PD[0][1][0], {0}PA[5][1],\n"
      "        {0}PA[5][1][3:2], {0}PA[5][1][0], {0}PF[1][1],\n"
      "        {0}PF[1][1][3:2], {0}PF[1][1][0]);\n"
      "    $display(\"%b%b%b %b%b%b %b%b%b %0d %0d %b %b %b\", {0}PR[0][0],\n"
      "        {0}PR[0][3], {0}PR[0][7], {0}PRD[0][0], {0}PRD[0][3],\n"
      "        {0}PRD[0][7], {0}PRA[\"k\"][0], {0}PRA[\"k\"][3],\n"
      "        {0}PRA[\"k\"][7], {0}PS[0][1], {0}PS[0][0], {0}PR[0][0:3],\n"
      "        {0}PRD[0][0:3], {0}PRA[\"k\"][0:3]);\n"
      "  end\n",
      p);
}

TEST(VariableSizeElementSelectSim,
     AParameterElementSelectUsesItsPackedDimsInEachScope) {
  const std::string kParams(kElementParams);
  const std::vector<std::string> kPlaces = {
      "module m;\n" + kParams + ElementParamReads("") + "endmodule\n",
      "package pk;\n" + kParams + "endpackage\nmodule m;\n" +
          ElementParamReads("pk::") + "endmodule\n",
      kParams + "module m;\n" + ElementParamReads("") + "endmodule\n",
  };
  for (const std::string& src : kPlaces) {
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f),
              "b 10 1 b 10 1 b 10 1 b 10 1\n"
              "011 011 011 -4 3 0001 0001 0001\n")
        << src;
    EXPECT_FALSE(f.has_errors) << src;
  }
}

constexpr std::array<std::string_view, 6> kClassElementParams = {
    "parameter logic [1:0][3:0] D [] = '{8'h00, 8'hB4}",
    "parameter logic [1:0][3:0] Q [$] = '{8'hB4}",
    "parameter logic [1:0][3:0] AA [int] = '{5: 8'hB4}",
    "parameter logic [1:0][3:0] A [2] = '{8'h00, 8'hB4}",
    "parameter logic [0:7] R [$] = '{8'h1F}",
    "parameter n_t [1:0] SQ [$] = '{8'hC3}",
};

std::string ClassElementParamReads(std::string_view p) {
  return std::format(
      "$sformatf(\"%h %b %b %h %b %b %h %b %b %h %b %b %b%b%b %b %0d %0d "
      "%0d\",\n"
      "        {0}D[1][1], {0}D[1][1][3:2], {0}D[1][1][0], {0}Q[0][1],\n"
      "        {0}Q[0][1][3:2], {0}Q[0][1][0], {0}AA[5][1],\n"
      "        {0}AA[5][1][3:2], {0}AA[5][1][0], {0}A[1][1],\n"
      "        {0}A[1][1][3:2], {0}A[1][1][0], {0}R[0][0], {0}R[0][3],\n"
      "        {0}R[0][7], {0}R[0][0:3], {0}SQ[0][1], {0}SQ[0][0],\n"
      "        {0}SQ[0][1][3])",
      p);
}

std::string ClassElementParamPlace(bool in_ports) {
  std::string src = "typedef logic signed [3:0] n_t;\nclass C";
  src += in_ports ? " #(" : ";\n";
  for (std::size_t i = 0; i < kClassElementParams.size(); ++i) {
    src += in_ports ? std::format("{}\n    {}", i == 0 ? "" : ",",
                                  kClassElementParams[i])
                    : std::format("  {};\n", kClassElementParams[i]);
  }
  if (in_ports) src += ");\n";
  const std::string kScope = in_ports ? "C#()::" : "C::";
  return src + "  static function string st();\n    return " +
         ClassElementParamReads("") +
         ";\n  endfunction\n  function string n();\n    return " +
         ClassElementParamReads("") +
         ";\n  endfunction\nendclass\nmodule m;\n  C c = new;\n"
         "  initial begin\n    $display(\"%s\", " +
         kScope + "st());\n    $display(\"%s\", c.n());\n" +
         "    $display(\"%s\", " + ClassElementParamReads(kScope) +
         ");\n  end\nendmodule\n";
}

TEST(VariableSizeElementSelectSim,
     AClassParameterElementSelectUsesItsPackedDimsInEachMethodAndScope) {
  for (const bool kInPorts : {false, true}) {
    SimFixture f;
    const std::string kSrc = ClassElementParamPlace(kInPorts);
    EXPECT_EQ(RunCapture(kSrc, f),
              "b 10 1 b 10 1 b 10 1 b 10 1 011 0001 -4 3 1\n"
              "b 10 1 b 10 1 b 10 1 b 10 1 011 0001 -4 3 1\n"
              "b 10 1 b 10 1 b 10 1 b 10 1 011 0001 -4 3 1\n")
        << kSrc;
    EXPECT_FALSE(f.has_errors) << kSrc;
  }
}

std::string HandleSelects(std::string_view p) {
  return std::format(
      "    {0}q[0][1] = 4'h9;\n"
      "    {0}d[0][1][3:2] = 2'b10;\n"
      "    {0}aa[5][0][0] = 1'b1;\n"
      "    {0}a[1][1][0] = 1'b1;\n"
      "    $display(\"%h %b %b %h %h %h %h\", {0}q[0][1], {0}d[0][1][3:2],\n"
      "             {0}aa[5][1][0], {0}q[0], {0}d[0], {0}aa[5], {0}a[1]);\n",
      p);
}

std::string StaticDecls(std::string_view decls) {
  std::string out;
  std::size_t pos = 0;
  while (pos < decls.size()) {
    const std::size_t kEnd = decls.find('\n', pos);
    out += "  static" + std::string(decls.substr(pos + 1, kEnd - pos));
    pos = kEnd + 1;
  }
  return out;
}

TEST(VariableSizeElementSelectSim,
     AClassPropertyElementSelectWorksThroughAHandleAndTheClassScope) {
  const std::string kBody =
      std::string(kElementBody) + std::string(kSignedBody);
  const std::string kRun = "function string run();\n    string s;\n" + kBody +
                           "    return s;\n  endfunction\n";
  const std::string kArrays =
      std::string(kElementArrays) + std::string(kSignedArray);
  const std::vector<std::string> kPlaces = {
      "class C;\n" + std::string(kNamedType) + kArrays + "  " + kRun +
          "endclass\nmodule m;\n  C c = new;\n"
          "  initial begin\n    $display(\"%s\", c.run());\n" +
          HandleSelects("c.") + "  end\nendmodule\n",
      "class C;\n" + std::string(kNamedType) + StaticDecls(kArrays) +
          "  static " + kRun +
          "endclass\nmodule m;\n"
          "  initial begin\n    $display(\"%s\", C::run());\n" +
          HandleSelects("C::") + "  end\nendmodule\n",
  };
  for (const std::string& src : kPlaces) {
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f),
              std::string(kElementPrinted) + " -4 3\n9 10 0 9c 8c 4d 5c\n")
        << src;
    EXPECT_FALSE(f.has_errors) << src;
  }
}

TEST(StructMemberArraySim, AMemberWithTwoUnpackedDimensionsSelectsEachElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct {\n"
                       "    int m [2][3];\n"
                       "    int d [1:0][-1:1];\n"
                       "    logic [3:0] g [2][2];\n"
                       "  } s_t;\n"
                       "  s_t st;\n"
                       "  initial begin\n"
                       "    st.m[1][2] = 7; st.m[0][1] = 4;\n"
                       "    st.d[0][-1] = 5; st.d[1][1] = 6;\n"
                       "    st.g[1][0] = 4'h9; st.g[1][0][2] = 1'b1;\n"
                       "    st.m[2][0] = 8; st.m[0][3] = 8;\n"
                       "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", "
                       "st.m[1][2], st.m[0][1],\n"
                       "             st.m[1][1], st.m[2][0], st.m[0][3], "
                       "st.d[0][-1], st.d[1][1]);\n"
                       "    $display(\"%h %b %h\", st.g[1][0], st.g[0][1], "
                       "st.g[1][0][3:2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "7 4 0 0 0 5 6\nd xxxx 3\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(StructMemberArraySim, AnArrayTypedefMemberAddsItsDimensionsAfterItsOwn) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module sub;\n"
                 "  typedef int row_t [3];\n"
                 "  typedef int mat_t [2][3];\n"
                 "  typedef struct { row_t m [2]; mat_t q; } s_t;\n"
                 "  s_t st;\n"
                 "  initial begin\n"
                 "    st.m[1][2] = 7; st.m[0][1] = 4; st.q[1][0] = 9;\n"
                 "    $display(\"%0d %0d %0d %0d %0d %0d\", st.m[1][2], "
                 "st.m[0][1], st.q[1][0],\n"
                 "             $size(st.m, 2), $unpacked_dimensions(st.m), "
                 "$size(st.q, 2));\n"
                 "  end\n"
                 "endmodule\n"
                 "module t;\n"
                 "  sub u0 ();\n"
                 "  sub u1 ();\n"
                 "endmodule\n",
                 f),
      "7 4 9 3 2 3\n7 4 9 3 2 3\n");
  EXPECT_FALSE(f.has_errors);
}

constexpr std::string_view kStagedTypes =
    "typedef logic [5:2] nib_t;\n"
    "typedef logic [1:0][3:0] pair_t;\n"
    "typedef nib_t [2:1] r_t;\n";

TEST(StagedPackedSelects, AVariableOfAMultiDimensionalTypedefSelectsEachStage) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(std::string(kStagedTypes) +
                     "module t;\n"
                     "  pair_t [1:0] vq [2];\n"
                     "  r_t z [3];\n"
                     "  initial begin\n"
                     "    vq[1] = 16'hA5C3; vq[0] = '0; vq[0][1][0] = 4'hF;\n"
                     "    z[0] = 8'h9E; z[1] = '0; z[1][1][5] = 1'b1;\n"
                     "    $display(\"%h %h %h %h %h\", vq[1][1], vq[1][1][0],\n"
                     "             vq[1][0][1][2:1], vq[1][1][1][3], vq[0]);\n"
                     "    $display(\"%h %h %h %h\", z[0][2], z[0][1][5:4], "
                     "z[0][2][2], z[1]);\n"
                     "  end\n"
                     "endmodule\n",
                 f),
      "a5 5 2 1 0f00\n9 3 1 08\n");
}

TEST(StagedPackedSelects, AMemberSelectsEachStageOfItsTypedef) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          std::string(kStagedTypes) +
              "typedef struct {\n"
              "  pair_t [1:0] q [2]; nib_t n [2]; nib_t [2:1] r [2];\n"
              "  nib_t nm; pair_t pm;\n"
              "} s_t;\n"
              "module t;\n"
              "  s_t st;\n"
              "  initial begin\n"
              "    st.q[1] = 16'hA5C3; st.q[0] = '0; st.q[0][1][0] = 4'hF;\n"
              "    st.n[0] = 4'b1001; st.n[1] = '0; st.n[1][4] = 1'b1;\n"
              "    st.r[1] = 8'h9E; st.r[0] = '0; st.r[0][1][5] = 1'b1;\n"
              "    st.nm = 4'b1001; st.pm = 8'hA5;\n"
              "    $display(\"%h %h %h %h %h\", st.q[1][1], st.q[1][1][0],\n"
              "             st.q[1][0][1][2:1], st.q[1][1][1][3], st.q[0]);\n"
              "    $display(\"%b %b %b %h\", st.n[0][5], st.n[0][3:2], "
              "st.n[0][2], st.n[1]);\n"
              "    $display(\"%h %h %b %h\", st.r[1][2], st.r[1][1][5:4], "
              "st.r[1][2][2], st.r[0]);\n"
              "    $display(\"%b %b %h %b\", st.nm[5], st.nm[3:2], st.pm[1], "
              "st.pm[0][3]);\n"
              "  end\n"
              "endmodule\n",
          f),
      "a5 5 2 1 0f00\n1 01 1 4\n9 3 1 08\n1 01 a 0\n");
}

TEST(StagedPackedSelects, AMemberReachedAnyWaySelectsTheStagesOfItsTypedef) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef logic [5:2] nib_t;\n"
          "typedef struct { nib_t n [2]; } us_t;\n"
          "typedef struct packed { nib_t [1:0] a; nib_t b; } ps_t;\n"
          "us_t ust;\n"
          "package pk;\n"
          "  typedef logic [5:2] pnib_t;\n"
          "  typedef struct { pnib_t n [2]; } ps2_t;\n"
          "  ps2_t pst;\n"
          "endpackage\n"
          "module t;\n"
          "  class C; us_t s; endclass\n"
          "  C c = new;\n"
          "  ps_t pp;\n"
          "  initial begin\n"
          "    ust.n[1] = 4'b1001; c.s.n[1] = 4'b0110; pk::pst.n[1] = "
          "4'b1100;\n"
          "    pp = 12'h9A5;\n"
          "    $display(\"%b %b %b %b\", ust.n[1][5:4], c.s.n[1][5:4],\n"
          "             pk::pst.n[1][3:2], pp.b[5:4]);\n"
          "    c.s.n[0] = '0; c.s.n[0][5] = 1'b1;\n"
          "    pk::pst.n[0] = '0; pk::pst.n[0][2] = 1'b1;\n"
          "    $display(\"%h %h %h %h\", c.s.n[0], pk::pst.n[0], pp.a[0], "
          "pp.a[1][3:2]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "10 01 00 01\n8 1 a 1\n");
}

TEST(StagedPackedSelects, EveryKindOfDeclarationKeepsTheStagesOfItsTypedef) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef logic [5:2] nib_t;\n"
          "typedef nib_t [2:1] r_t;\n"
          "r_t uz;\n"
          "package pk;\n"
          "  typedef logic [5:2] pnib_t;\n"
          "  typedef pnib_t [2:1] pr_t;\n"
          "  typedef nib_t [2:1] pu_t;\n"
          "  pr_t pz;\n"
          "  pr_t pza [2];\n"
          "  pu_t pu;\n"
          "endpackage\n"
          "module sub(input r_t iz, input var r_t vz, input nib_t nz,\n"
          "           output r_t oz);\n"
          "  assign oz = iz;\n"
          "  initial #1 $display(\"%h %h %b %0d %0d %0d\", iz[1][5:4], "
          "vz[1][5:4],\n"
          "                      nz[5], $left(iz, 2), $left(vz, 2), "
          "$left(nz));\n"
          "endmodule\n"
          "module t;\n"
          "  r_t a, b, c;\n"
          "  nib_t n;\n"
          "  wire r_t w = 8'h9E;\n"
          "  sub s(.iz(a), .vz(c), .nz(n), .oz(b));\n"
          "  initial begin\n"
          "    a = 8'h9E; c = 8'h9E; n = 4'b1001; uz = 8'h9E;\n"
          "    pk::pz = 8'h9E; pk::pza[1] = 8'h9E; pk::pu = 8'h9E;\n"
          "    #2 $display(\"%h %h %h %h %h %h\", uz[1][5:4], "
          "pk::pz[1][5:4],\n"
          "                pk::pza[1][1][5:4], pk::pu[1][5:4], w[1][5:4], "
          "b[2]);\n"
          "    $display(\"%0d %0d %0d %0d %0d\", $left(uz, 2), $left(pk::pz, "
          "2),\n"
          "             $left(pk::pza, 3), $left(pk::pu, 2), $left(w, 2));\n"
          "  end\n"
          "endmodule\n",
          f),
      "3 3 1 5 5 5\n3 3 3 3 3 9\n5 5 5 5 5\n");
}

TEST(StagedPackedSelects, AVariableOverATypeParameterSelectsEachStage) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("typedef logic [5:2] nib_t;\n"
                 "module m #(parameter type U = nib_t [2:1],\n"
                 "           parameter type T = logic [2:0][1:0]);\n"
                 "  U [1:0] b;\n"
                 "  U c;\n"
                 "  T [1:0] a;\n"
                 "  string s;\n"
                 "  initial begin\n"
                 "    b = '0; b[1][2][5:4] = 2'b11; c = '0; c[2][3:2] = "
                 "2'b10;\n"
                 "    a = '0; a[1][2][1] = 1'b1; a[0][1] = 2'b11;\n"
                 "    s = $sformatf(\"%h %h %h %h %h\", b[1][2], b, c[2], "
                 "a[1], a);\n"
                 "  end\n"
                 "endmodule\n"
                 "module top;\n"
                 "  m u1();\n"
                 "  m #(.U(logic [3:2][5:2]), .T(logic [3:1][1:0])) u2();\n"
                 "  initial #1 $display(\"%s\\n%s\", u1.s, u2.s);\n"
                 "endmodule\n",
                 f),
      "c c000 2 20 80c\nc 0c00 2 08 203\n");
}

TEST(TypedefOfAPackedArrayOfStructures,
     MayReadAConstantOfTheModuleInItsBounds) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic a; logic b; } two;
module t;
  localparam int W = 2;
  typedef two [W-1:0] pair;
  typedef struct packed { logic a; logic b; } [W-1:0] arr;
  struct { pair m; int k; } h;
  struct { arr m; int k; } j;
  initial begin
    h.m = 4'b1001;
    j.m = 4'b1001;
    $write("%b %b %b %b ", h.m, j.m, h.m[1], j.m[1]);
    $display("%b %b", h.m[0].b, j.m[0].b);
  end
endmodule
)",
                       f),
            "1001 1001 10 10 1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TypedefOfAPackedArrayOfStructures, GivesAMemberAPatternOfItsElements) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic a; logic b; } two;
typedef two [1:0] pair;
typedef struct packed { logic a; logic b; } [1:0] arr;
module t;
  struct { pair m; int k; } h;
  struct { arr m; int k; } j;
  struct { two [1:0] m; int k; } g;
  initial begin
    h = '{m: '{2'b10, 2'b01}, k: 3};
    j = '{m: '{2'b10, 2'b01}, k: 3};
    g = '{m: '{2'b10, 2'b01}, k: 3};
    $display("%b %b %b", h.m, j.m, g.m);
  end
endmodule
)",
                       f),
            "1001 1001 1001\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TypedefOfAPackedArrayOfStructures,
     OfANamedPackageGivesAPropertyItsElements) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p;
  typedef struct packed { logic a; logic b; } two;
  typedef two [1:0] pair;
endpackage
module t;
  class C;
    p::pair n;
    p::two [1:0] s;
    static p::pair u;
  endclass
  C c;
  initial begin
    c = new;
    c.n = 4'b1001;
    c.s = 4'b1001;
    C::u = 4'b1001;
    c.n[1].b = 1;
    c.s[1].b = 1;
    C::u[1].b = 1;
    $display("%b %b %b", c.n, c.s, C::u);
    $display("%b %b %b", c.n[1].a, c.s[1].a, C::u[1].a);
  end
endmodule
)",
                       f),
            "1101 1101 1101\n1 1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PackedArrayOfAStructureInPlace, HasATypeAndItsElementsAnother) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  typedef struct packed { logic a; } [1:0] arr;
  struct packed { logic a; } [1:0] n;
  arr k;
  var type(n) a;
  var type(k) b;
  var type(k[1]) c;
  var type(n[0]) d;
  initial $display("%0d %0d %0d %0d", $bits(a), $bits(b), $bits(c), $bits(d));
endmodule
)",
                       f),
            "2 2 1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SpecializationsByAPackedArray, EachValueOfAnArrayIsOneOfItsOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  typedef struct packed { logic a; logic b; } [1:0] arr;
  class C #(arr v = 4'b1111);
    static int n;
  endclass
  initial begin
    C #(4'b1001)::n = 1;
    C #(4'b0001)::n = 2;
    $display("%0d %0d", C #(4'b1001)::n, C #(4'b0001)::n);
  end
endmodule
)",
                       f),
            "1 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PackedArrayOfAStructureInPlace, IsSignedAsAWholeAlone) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  struct packed signed { logic [1:0] a; } [1:0] n;
  logic signed [7:0] x;
  initial begin
    n = 4'b1001;
    x = n;
    $display("%b", x);
    x = n[1];
    $display("%b %0d", x, $bits(n[1]));
  end
endmodule
)",
                       f),
            "11111001\n00000010 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PackedArrayOfAStructureInPlace, GivesItsSignToItsTypeAlone) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  struct packed signed { logic [1:0] a; } [1:0] n;
  var type(n) whole;
  var type(n[1]) element;
  logic signed [7:0] x;
  initial begin
    whole = 4'b1001;
    x = whole;
    $display("%b", x);
    element = 2'b10;
    x = element;
    $display("%b %0d", x, $bits(element));
  end
endmodule
)",
                       f),
            "11111001\n00000010 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PackedArrayOfAStructure, HasASignedElementOnlyOfANamedSignedType) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  typedef struct packed signed { logic [1:0] a; } [1:0] arr;
  typedef struct packed signed { logic [1:0] a; } one;
  arr k;
  one [1:0] m;
  var type(k[1]) plain;
  var type(m[1]) named;
  logic signed [7:0] x;
  initial begin
    plain = 2'b10;
    x = plain;
    $display("%b", x);
    named = 2'b10;
    x = named;
    $display("%b", x);
  end
endmodule
)",
                       f),
            "00000010\n11111110\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
