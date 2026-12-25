#include <gtest/gtest.h>

#include <cstdint>
#include <string_view>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_config_params.h"
#include "helpers_dollar_param_reports.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(DollarConstantElaboration,
     DollarSelectsANameOfEveryDeclarationKindOnlyWhenItIsAQueue) {
  ElabFixture f;
  Elaborate(
      "typedef int UQ [$];\n"
      "int ui;\n"
      "int uq [$];\n"
      "int R01 [$];\n"
      "int Rq [$];\n"
      "int R [$];\n"
      "int S2 [$];\n"
      "int S5 [$];\n"
      "parameter int UN = 2;\n"
      "parameter UQ UNQ = '{2};\n"
      "typedef enum {U0, U1} ue_t;\n"
      "function int uf();\n"
      "  uf = uf[$];\n"
      "  uf = UN[$];\n"
      "  uf = UNQ[$];\n"
      "  uf = U1[$];\n"
      "endfunction\n"
      "function UQ ug();\n"
      "  ug = '{1};\n"
      "  uf = ug[$];\n"
      "endfunction\n"
      "package pk;\n"
      "  int pi;\n"
      "  int pq [$];\n"
      "  int pi2;\n"
      "  int pq2 [$];\n"
      "  parameter int PKN = 1;\n"
      "  typedef enum {P0, P1} pe_t;\n"
      "  function int pf();\n"
      "    pf = PKN[$];\n"
      "    pf = P0[$];\n"
      "    pf = pf[$];\n"
      "  endfunction\n"
      "endpackage\n"
      "package pk2;\n"
      "  import pk::*;\n"
      "  int y = pi[$];\n"
      "  int z = pq[$];\n"
      "endpackage\n"
      "class CH #(parameter int CP = 1, parameter UQ CPQ = '{1}, parameter CU "
      "= 4);\n"
      "  static int si;\n"
      "  static int sq [$];\n"
      "  parameter int CN = 2;\n"
      "  parameter UQ CNQ = '{2};\n"
      "  typedef enum {C0, C1} ce_t;\n"
      "  enum {D0, D1} dv;\n"
      "  int x;\n"
      "  function int cf();\n"
      "    cf = CP[$];\n"
      "    cf = CPQ[$];\n"
      "    cf = CU[$];\n"
      "    cf = CN[$];\n"
      "    cf = CNQ[$];\n"
      "    cf = C0[$];\n"
      "    cf = D1[$];\n"
      "    cf = cf[$];\n"
      "  endfunction\n"
      "  function UQ cg();\n"
      "    cg = '{1};\n"
      "    x = cg[$];\n"
      "  endfunction\n"
      "endclass\n"
      "interface ifi;\n"
      "  assign wi = 1'b0;\n"
      "  int xi;\n"
      "  int qi [$];\n"
      "  initial xi = wi[$];\n"
      "  initial xi = qi[$];\n"
      "endinterface\n"
      "module mi;\n"
      "  import pk::pi2, pk::pq2;\n"
      "  int x;\n"
      "  initial x = pi2[$];\n"
      "  initial x = pq2[$];\n"
      "endmodule\n"
      "module sub(input p);\n"
      "endmodule\n"
      "module subp #(parameter SP = 1);\n"
      "endmodule\n"
      "module top #(parameter int PN = 3, parameter UQ PQ = '{1, 2}, parameter "
      "PU = 1);\n"
      "  import pk::*;\n"
      "  parameter int N = 4;\n"
      "  parameter UQ NQ = '{1};\n"
      "  localparam type T = int;\n"
      "  localparam type TQ = UQ;\n"
      "  parameter T TP = 3;\n"
      "  parameter TQ TPQ = '{3};\n"
      "  parameter P = 5;\n"
      "  parameter PS = \"s\";\n"
      "  parameter PUA [2] = '{1, 2};\n"
      "  parameter PUQ [$] = '{1, 2};\n"
      "  parameter type(N) PTN = 3;\n"
      "  parameter PR = 1.5;\n"
      "  parameter PT = 1ns;\n"
      "  parameter PUU = '1;\n"
      "  parameter PNEG = -1;\n"
      "  parameter PSUM = 1 + 2;\n"
      "  parameter PCAT = {1'b1, 2'b0};\n"
      "  parameter PREP = {2{1'b1}};\n"
      "  localparam int LQQ [$][$] = '{'{1}};\n"
      "  subp #(.SP(LQQ)) spq ();\n"
      "  typedef enum {E0, E1} e_t;\n"
      "  typedef enum {R[2], S[3:4], W[10:11]} r_t;\n"
      "  enum {F0, F1} ev;\n"
      "  typedef int I0;\n"
      "  typedef I0 I1;\n"
      "  typedef I1 I2;\n"
      "  typedef I2 I3;\n"
      "  typedef I3 I4;\n"
      "  typedef I4 I5;\n"
      "  typedef I5 I6;\n"
      "  typedef I6 I7;\n"
      "  typedef I7 I8;\n"
      "  typedef I8 I9;\n"
      "  typedef I9 I10;\n"
      "  typedef I10 I11;\n"
      "  typedef I11 I12;\n"
      "  typedef I12 I13;\n"
      "  typedef I13 I14;\n"
      "  typedef I14 I15;\n"
      "  typedef I15 I16;\n"
      "  typedef I16 I17;\n"
      "  typedef I17 I18;\n"
      "  typedef I18 I19;\n"
      "  typedef I19 I20;\n"
      "  I20 deep;\n"
      "  int arr [3];\n"
      "  UQ qarr [3];\n"
      "  typedef int IT;\n"
      "  int m2 [2][3];\n"
      "  logic [3:0] pv2;\n"
      "  int aa3 [IT];\n"
      "  int aa2 [string];\n"
      "  int da [];\n"
      "  int x;\n"
      "  genvar g2;\n"
      "  assign w = 1'b1;\n"
      "  assign {wc1, wc2} = 2'b0;\n"
      "  sub s1(.p(pw));\n"
      "  ifi ii();\n"
      "  mi mii();\n"
      "  function int fr();\n"
      "    fr = fr[$];\n"
      "  endfunction\n"
      "  function UQ fq();\n"
      "    fq = '{1};\n"
      "    x = fq[$];\n"
      "  endfunction\n"
      "  task tk;\n"
      "    x = tk[$];\n"
      "  endtask\n"
      "  sequence sq1(int v, UQ vq, u);\n"
      "    v[$] == 0 ##1\n"
      "    vq[$] == 0 ##1\n"
      "    u[$] == 0;\n"
      "  endsequence\n"
      "  sequence sq2;\n"
      "    int l;\n"
      "    I0 l2;\n"
      "    (1, l = 0, l2 = 0) ##1\n"
      "    l[$] == 0 ##1\n"
      "    l2[$] == 0;\n"
      "  endsequence\n"
      "  property pp(int v, UQ vq, u);\n"
      "    v[$] == 0 and\n"
      "    vq[$] == 0 and\n"
      "    u[$] == 0;\n"
      "  endproperty\n"
      "  for (genvar gv = 0; gv < 2; gv++) begin : gb\n"
      "    int gq [$];\n"
      "    initial x = gv[$];\n"
      "    initial x = gq[$];\n"
      "  end\n"
      "  for (g2 = 0; g2 < 2; g2++) begin : gc\n"
      "    initial x = g2[$];\n"
      "  end\n"
      "  initial begin\n"
      "    typedef enum {L0, L1} l_t;\n"
      "    enum {M0, M1} lv;\n"
      "    localparam int LP = 3;\n"
      "    localparam LPU = 4;\n"
      "    localparam LPQ = NQ;\n"
      "    localparam type LTQ = UQ;\n"
      "    localparam type LTI = int;\n"
      "    LTQ lq;\n"
      "    LTI li;\n"
      "    x = PN[$];\n"
      "    x = PQ[$];\n"
      "    x = PU[$];\n"
      "    x = PU[0][$];\n"
      "    x = N[$];\n"
      "    x = NQ[$];\n"
      "    x = TP[$];\n"
      "    x = TPQ[$];\n"
      "    x = P[$];\n"
      "    x = P[0][$];\n"
      "    x = spq.SP[0][$];\n"
      "    x = PS[$];\n"
      "    x = pi[$];\n"
      "    x = pq[$];\n"
      "    x = E0[$];\n"
      "    x = F1[$];\n"
      "    x = R1[$];\n"
      "    x = S4[$];\n"
      "    x = W11[$];\n"
      "    x = P0[$];\n"
      "    x = L1[$];\n"
      "    x = M0[$];\n"
      "    x = pk::pi[$];\n"
      "    x = pk::pq[$];\n"
      "    x = $unit::ui[$];\n"
      "    x = $unit::uq[$];\n"
      "    x = CH#()::si[$];\n"
      "    x = CH#()::sq[$];\n"
      "    x = CH#()::CN[$];\n"
      "    x = deep[$];\n"
      "    x = w[$];\n"
      "    x = pw[$];\n"
      "    foreach (arr[i]) x = i[$];\n"
      "    foreach (qarr[k]) x = qarr[k][$];\n"
      "    x = PUA[$];\n"
      "    x = PUQ[$];\n"
      "    x = PTN[$];\n"
      "    x = PR[$];\n"
      "    x = PT[$];\n"
      "    x = PUU[$];\n"
      "    x = PNEG[$];\n"
      "    x = PSUM[$];\n"
      "    x = PCAT[$];\n"
      "    x = PREP[$];\n"
      "    x = R01[$];\n"
      "    x = Rq[$];\n"
      "    x = R[$];\n"
      "    x = S2[$];\n"
      "    x = S5[$];\n"
      "    x = LP[$];\n"
      "    x = LPU[$];\n"
      "    x = LPQ[$];\n"
      "    x = lq[$];\n"
      "    x = li[$];\n"
      "    x = wc1[$];\n"
      "    foreach (m2[i2, j]) x = j[$];\n"
      "    foreach (m2[, k2]) x = k2[$];\n"
      "    foreach (pv2[b]) x = b[$];\n"
      "    foreach (aa3[ik]) x = ik[$];\n"
      "    foreach (aa2[sk]) x = sk[$];\n"
      "    foreach (da[di]) x = di[$];\n"
      "  end\n"
      "endmodule\n",
      f);
  ExpectDollarReportedOnlyOn(
      f, {13,  14,  16,  30,  31,  32,  37,  49,  51,  52,  54,  55,  56,  67,
          73,  143, 153, 161, 162, 165, 171, 175, 187, 189, 190, 191, 193, 195,
          196, 198, 199, 201, 202, 203, 204, 205, 206, 207, 208, 209, 211, 213,
          215, 216, 217, 218, 219, 221, 223, 224, 225, 226, 227, 228, 229, 230,
          236, 237, 240, 241, 242, 243, 244, 245, 246, 247},
      {15,  20,  38,  50,  53,  60,  68,  74,  147, 150, 154,
       155, 166, 167, 172, 188, 192, 194, 197, 200, 210, 212,
       214, 220, 222, 231, 232, 233, 234, 235, 238, 239});
}

TEST(DollarConstantElaboration,
     DollarSelectsAMemberOrElementOnlyWhenItIsAQueue) {
  ElabFixture f;
  Elaborate(
      "typedef int UQ [$];\n"
      "package pk;\n"
      "  class PKC;\n"
      "    int f;\n"
      "    int q [$];\n"
      "  endclass\n"
      "endpackage\n"
      "class CH;\n"
      "  int f;\n"
      "  int q [$];\n"
      "  static int sf;\n"
      "  static int ssq [$];\n"
      "  CH nxt;\n"
      "  function void m();\n"
      "    int x;\n"
      "    x = this.f[$];\n"
      "    x = this.q[$];\n"
      "    x = this.nxt.f[$];\n"
      "    x = this.nxt.q[$];\n"
      "  endfunction\n"
      "endclass\n"
      "class CD extends CH;\n"
      "  function void m2();\n"
      "    int x;\n"
      "    x = super.f[$];\n"
      "    x = super.q[$];\n"
      "  endfunction\n"
      "endclass\n"
      "class CT #(type T = int);\n"
      "  typedef T TT;\n"
      "  T t;\n"
      "  function void f();\n"
      "    int x;\n"
      "    x = t[0][$];\n"
      "    foreach (t[i]) x = i[$];\n"
      "  endfunction\n"
      "endclass\n"
      "class CB;\n"
      "  parameter int CBP = 1;\n"
      "endclass\n"
      "class CO #(type T = int);\n"
      "  class CI;\n"
      "    int f;\n"
      "    T q [$];\n"
      "  endclass\n"
      "endclass\n"
      "class CO2;\n"
      "  int f;\n"
      "  int q [$];\n"
      "  extern function void m();\n"
      "endclass\n"
      "function void CO2::m();\n"
      "  int x;\n"
      "  x = this.f[$];\n"
      "  x = this.q[$];\n"
      "  x = f[$];\n"
      "  x = q[$];\n"
      "endfunction\n"
      "interface ifc;\n"
      "  int v;\n"
      "  int q [$];\n"
      "  modport mp(input v, input q);\n"
      "endinterface\n"
      "module sub #(type T = int);\n"
      "  int v;\n"
      "  int q [$];\n"
      "  T tv;\n"
      "endmodule\n"
      "module sub2 #(parameter int HP = 1, parameter [3:0] HV = 2, parameter "
      "signed HS = 3);\n"
      "  parameter int BP = 1;\n"
      "endmodule\n"
      "module mpm(ifc.mp i, ifc j);\n"
      "  int x;\n"
      "  initial begin\n"
      "    x = i.v[$];\n"
      "    x = i.q[$];\n"
      "    x = j.v[$];\n"
      "    x = j.q[$];\n"
      "  end\n"
      "endmodule\n"
      "module top;\n"
      "  module inner;\n"
      "    int iv;\n"
      "    int iq [$];\n"
      "  endmodule\n"
      "  inner in1();\n"
      "  sub2 w2();\n"
      "  pk::PKC ph;\n"
      "  CO#(int)::CI hi;\n"
      "  struct { struct { int f; int q [$]; } in2; } nn;\n"
      "  struct { CT#(UQ)::TT m; } sm;\n"
      "  struct { pk::PKC c; } sc;\n"
      "  typedef struct { int f; int q [$]; } s_t;\n"
      "  typedef struct { s_t in; UQ uq; } n_t;\n"
      "  typedef union { int f; int g; } u_t;\n"
      "  typedef struct packed { logic [7:0] f; logic [7:0] g; } p_t;\n"
      "  s_t st;\n"
      "  s_t sa [2];\n"
      "  n_t nt;\n"
      "  u_t un;\n"
      "  p_t ps;\n"
      "  struct { int f; int q [$]; } an;\n"
      "  CH h;\n"
      "  CT#(int) h1;\n"
      "  CT#(UQ) h2;\n"
      "  ifc u();\n"
      "  ifc ua2 [2] ();\n"
      "  virtual ifc vi;\n"
      "  sub s();\n"
      "  sub #(.T(UQ)) s2();\n"
      "  mpm mm(u, u);\n"
      "  int a2 [2];\n"
      "  int q1 [$];\n"
      "  int qa [$][2];\n"
      "  int aq [2][$];\n"
      "  int aa [string][$];\n"
      "  UQ ua [2];\n"
      "  logic [3:0][7:0] pv;\n"
      "  string str;\n"
      "  int x;\n"
      "  typedef type(a2[0]) TA;\n"
      "  typedef type(aq[0]) TB;\n"
      "  typedef type(st.f) TC;\n"
      "  typedef type(st.q) TD;\n"
      "  typedef type(a2[0:1]) TE;\n"
      "  typedef type(pv[1:0]) TG;\n"
      "  TA ta;\n"
      "  TB tb;\n"
      "  TC tc;\n"
      "  TD td;\n"
      "  TE te;\n"
      "  TG tg;\n"
      "  for (genvar g = 0; g < 1; g++) begin : gb\n"
      "    int gv;\n"
      "    int gq [$];\n"
      "  end\n"
      "  if (1) begin : ga\n"
      "    int v;\n"
      "    int q [$];\n"
      "  end\n"
      "  case (1)\n"
      "    1: begin : gc\n"
      "      int v;\n"
      "      int q [$];\n"
      "    end\n"
      "  endcase\n"
      "  initial begin : blk\n"
      "    int bv;\n"
      "    int bq [$];\n"
      "    x = st.f[$];\n"
      "    x = st.q[$];\n"
      "    x = sa[0].f[$];\n"
      "    x = sa[0].q[$];\n"
      "    x = nt.in.f[$];\n"
      "    x = nt.in.q[$];\n"
      "    x = nt.uq[$];\n"
      "    x = un.f[$];\n"
      "    x = ps.f[$];\n"
      "    x = an.f[$];\n"
      "    x = an.q[$];\n"
      "    x = h.f[$];\n"
      "    x = h.q[$];\n"
      "    x = h.nxt.f[$];\n"
      "    x = h.nxt.q[$];\n"
      "    x = h.sf[$];\n"
      "    x = h1.t[$];\n"
      "    x = h2.t[$];\n"
      "    x = u.v[$];\n"
      "    x = u.q[$];\n"
      "    x = ua2[0].v[$];\n"
      "    x = ua2[0].q[$];\n"
      "    x = ua2[$].q[0];\n"
      "    x = vi.v[$];\n"
      "    x = vi.q[$];\n"
      "    x = s.v[$];\n"
      "    x = s.q[$];\n"
      "    x = s2.v[$];\n"
      "    x = s2.tv[$];\n"
      "    x = mm.x[$];\n"
      "    x = top.x[$];\n"
      "    x = top.q1[$];\n"
      "    x = top.qa[0][$];\n"
      "    x = top.aq[0][$];\n"
      "    x = $root.top.x[$];\n"
      "    x = $root.top.q1[$];\n"
      "    x = gb[0].gv[$];\n"
      "    x = gb[0].gq[$];\n"
      "    x = gb[$].gq[0];\n"
      "    x = ga.v[$];\n"
      "    x = ga.q[$];\n"
      "    x = gc.v[$];\n"
      "    x = gc.q[$];\n"
      "    x = blk.bv[$];\n"
      "    x = blk.bq[$];\n"
      "    x = a2[0][$];\n"
      "    x = qa[0][$];\n"
      "    x = qa[$][0];\n"
      "    x = aq[0][$];\n"
      "    x = aa[\"k\"][$];\n"
      "    x = ua[0][$];\n"
      "    x = pv[0][$];\n"
      "    x = str[0][$];\n"
      "    x = ta[$];\n"
      "    x = tb[$];\n"
      "    x = tc[$];\n"
      "    x = td[$];\n"
      "    x = te[$];\n"
      "    x = tg[$];\n"
      "    x = w2.HP[$];\n"
      "    x = w2.HV[$];\n"
      "    x = w2.HS[$];\n"
      "    x = w2.BP[$];\n"
      "    x = CB#(.CBP(5))::CBP[$];\n"
      "    x = ph.f[$];\n"
      "    x = ph.q[$];\n"
      "    x = hi.f[$];\n"
      "    x = hi.q[$];\n"
      "    x = nn.in2.f[$];\n"
      "    x = nn.in2.q[$];\n"
      "    x = sm.m[$];\n"
      "    x = sc.c.f[$];\n"
      "    x = sc.c.q[$];\n"
      "    x = CH::sf[$];\n"
      "    x = CH::ssq[$];\n"
      "    x = in1.iv[$];\n"
      "    x = in1.iq[$];\n"
      "    fork : fk\n"
      "      int fv;\n"
      "      int fq [$];\n"
      "    join\n"
      "    x = fk.fv[$];\n"
      "    x = fk.fq[$];\n"
      "  end\n"
      "endmodule\n",
      f);
  ExpectDollarReportedOnlyOn(
      f, {16,  18,  25,  34,  35,  54,  56,  75,  77,  150, 152, 154, 157, 158,
          159, 161, 163, 165, 166, 168, 170, 172, 173, 175, 177, 179, 180, 182,
          184, 186, 188, 189, 191, 193, 195, 196, 201, 202, 203, 205, 207, 208,
          209, 210, 211, 212, 213, 214, 216, 218, 221, 223, 225, 231},
      {17,  19,  26,  55,  57,  76,  78,  151, 153, 155, 156, 160, 162, 164,
       167, 169, 171, 174, 176, 178, 181, 183, 185, 187, 190, 192, 194, 197,
       198, 199, 200, 204, 206, 215, 217, 219, 220, 222, 224, 226, 232});
}

TEST(DollarConstantElaboration, DollarSelectsOnlyAQueueInTheBodyOfALet) {
  ElabFixture f;
  Elaborate(
      "package pkl;\n"
      "  int pv [2];\n"
      "  int pq [$];\n"
      "  let pl1 = pv[$];\n"
      "  let pl2 = pq[$];\n"
      "endpackage\n"
      "int uv [2];\n"
      "int uq [$];\n"
      "let ul1 = uv[$];\n"
      "let ul2 = uq[$];\n"
      "interface il;\n"
      "  int iv [2];\n"
      "  int iq [$];\n"
      "  let il1 = iv[$];\n"
      "  let il2 = iq[$];\n"
      "endinterface\n"
      "program pl;\n"
      "  int gv [2];\n"
      "  int gq [$];\n"
      "  let pg1 = gv[$];\n"
      "  let pg2 = gq[$];\n"
      "endprogram\n"
      "checker ckl;\n"
      "  int cv [2];\n"
      "  int cq [$];\n"
      "  let cl1 = cv[$];\n"
      "  let cl2 = cq[$];\n"
      "endchecker\n"
      "module top;\n"
      "  int v [4];\n"
      "  int q [$];\n"
      "  int x;\n"
      "  let lf1 = v[$];\n"
      "  let lf2 = q[$];\n"
      "  let lf3(int a) = a[$];\n"
      "  let lf4(int a [$]) = a[$];\n"
      "  let lf5(a) = a[$];\n"
      "  let lf6(untyped a) = a[$];\n"
      "  let lf7(logic [3:0] a) = a[$];\n"
      "  let lf8([3:0] a) = a[$];\n"
      "  let lf9(int v [$]) = v[$];\n"
      "  let lf10(int q) = q[$];\n"
      "  let lf11(type(v) a) = a[$];\n"
      "  let lf12(type(q) a) = a[$];\n"
      "  let lf13(a = $) = a;\n"
      "  let lf14(a = q[$]) = a;\n"
      "  if (1) begin : gl\n"
      "    let gl1 = v[$];\n"
      "    let gl2 = q[$];\n"
      "  end\n"
      "  function int fl();\n"
      "    let fl1 = v[$];\n"
      "    let fl2 = q[$];\n"
      "    return 0;\n"
      "  endfunction\n"
      "  task tl();\n"
      "    let tl1 = v[$];\n"
      "    let tl2 = q[$];\n"
      "  endtask\n"
      "  initial begin\n"
      "    let bl1 = v[$];\n"
      "    let bl2 = q[$];\n"
      "    x = lf5($);\n"
      "    x = lf5(q[$]);\n"
      "  end\n"
      "  il ii ();\n"
      "  pl pp ();\n"
      "  ckl ck ();\n"
      "endmodule\n",
      f);
  ExpectDollarReportedOnlyOn(
      f, {4, 9, 14, 20, 26, 33, 35, 39, 40, 42, 43, 45, 48, 52, 57, 61, 63},
      {5, 10, 15, 21, 27, 34, 36, 37, 38, 41, 44, 46, 49, 53, 58, 62, 64});
}

TEST(DollarConstantElaboration,
     DollarSelectsThroughAnUnboundTypeParameterOnlyWhenItIsAQueue) {
  ElabFixture f;
  Elaborate(
      "class W3 #(type T);\n"
      "  typedef T::X TX;\n"
      "  TX v;\n"
      "  T h;\n"
      "  int x;\n"
      "  function void f();\n"
      "    x = v[$];\n"
      "    x = h.q[$];\n"
      "    x = x[$];\n"
      "  endfunction\n"
      "endclass\n"
      "module top;\n"
      "endmodule\n",
      f);
  ExpectDollarReportedOnlyOn(f, {9}, {7, 8});
}

TEST(DollarConstantElaboration,
     DollarSelectThroughANameDesignatingNothingLeavesThatNameReported) {
  ElabFixture f;
  Elaborate(
      "module top;\n"
      "  localparam A = B;\n"
      "  localparam B = A;\n"
      "  typedef int T;\n"
      "  T v;\n"
      "  struct { int f; } s;\n"
      "  int x;\n"
      "  int q [$];\n"
      "  nomod u ();\n"
      "  virtual noifc vi;\n"
      "  function void NoClass::m();\n"
      "    x = x[$];\n"
      "    x = q[$];\n"
      "  endfunction\n"
      "  initial begin\n"
      "    x = A[$];\n"
      "    x = v.m[$];\n"
      "    x = s.nosuch[$];\n"
      "    x = nosuch.v[$];\n"
      "    x = nopkg::v[$];\n"
      "    x = u.v[$];\n"
      "    x = vi.v[$];\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(
      ReportedError(diags, "'B' is used before its declaration", 2, "6.5"));
  EXPECT_TRUE(ReportedError(diags, "unknown module 'nomod'", 9, "23.3.2"));
  EXPECT_TRUE(ReportedError(
      diags, "unknown interface 'noifc' in virtual interface declaration", 10,
      "25.9"));
  EXPECT_TRUE(ReportedError(
      diags, "'m' is not a built-in method of the integral or real value 'v'",
      17, "23.7"));
  EXPECT_TRUE(ReportedError(
      diags, "the structure of 's' has no member named 'nosuch'", 18, "23.7"));
  EXPECT_TRUE(ReportedError(
      diags, "hierarchical name 'nosuch' resolves to no declaration", 19,
      "23.8"));
  EXPECT_TRUE(ReportedError(
      diags, "reference to unresolved package or scope 'nopkg'", 20, "26.3"));
  ExpectDollarReportedOnlyOn(f, {12}, {13});
}

TEST(DollarConstantElaboration,
     OverrideNamingADollarParameterOfAnotherTypeIsRejected) {
  ElabFixture f;
  Elaborate(
      "module s #(parameter real R = 1.0, parameter int N = 1);\n"
      "endmodule\n"
      "module b;\n"
      "  parameter real R = 1.0;\n"
      "endmodule\n"
      "module m;\n"
      "  parameter int P = $;\n"
      "  s #(.R(P)) u1();\n"
      "  s #(P, P) u2();\n"
      "  b #(.R(P)) u3();\n"
      "  s #(.N(P)) u4();\n"
      "  if (1) begin : g\n"
      "    s #(.R(P)) u5();\n"
      "  end\n"
      "endmodule\n",
      f);
  for (uint32_t line : {8u, 9u, 10u, 13u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "'$' may be assigned only to a parameter of a "
                              "simple bit vector type, and parameter 'R' is "
                              "not one",
                              line, "6.20.7"))
        << line;
  }
  for (uint32_t line : {9u, 11u}) {
    EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                               "'$' may be assigned only to a parameter of a "
                               "simple bit vector type, and parameter 'N' is "
                               "not one",
                               line, "6.20.7"))
        << line;
  }
}

const RtlirParamDecl* ParamOfChild(const RtlirModule* parent,
                                   std::string_view inst,
                                   std::string_view param) {
  for (const auto& child : parent->children) {
    if (child.simple_inst_name != inst || child.resolved == nullptr) continue;
    for (const auto& p : child.resolved->params) {
      if (p.name == param) return &p;
    }
  }
  return nullptr;
}

const RtlirModule* ChildNamed(const RtlirModule* parent,
                              std::string_view inst) {
  for (const auto& child : parent->children) {
    if (child.simple_inst_name == inst) return child.resolved;
  }
  return nullptr;
}

TEST(DollarConstantElaboration,
     InstanceOverrideNamingADollarParameterPassesDollarOnInEveryPlace) {
  ElabFixture f;
  auto* design = Elaborate(
      "module s #(parameter int N = 4);\n"
      "endmodule\n"
      "module b;\n"
      "  parameter int N = 4;\n"
      "endmodule\n"
      "module mid #(parameter M = 4);\n"
      "  s #(.N(M)) leaf();\n"
      "endmodule\n"
      "module t;\n"
      "  parameter int P = $;\n"
      "  parameter int Q = 5;\n"
      "  s #(.N(P)) a();\n"
      "  s #(P) c();\n"
      "  s #(.N(Q)) d();\n"
      "  b #(.N(P)) e();\n"
      "  mid #(.M(P)) h();\n"
      "  mid #(.M(Q)) k();\n"
      "  if (1) begin : g\n"
      "    localparam int G = $;\n"
      "    s #(.N(P)) ga();\n"
      "    s #(P) gc();\n"
      "    s #(.N(G)) gl();\n"
      "    s #(.N(Q)) gd();\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const RtlirModule* top = design->top_modules[0];
  for (std::string_view inst : {"a", "c", "e", "ga", "gc", "gl"}) {
    const RtlirParamDecl* n = ParamOfChild(top, inst, "N");
    ASSERT_NE(n, nullptr) << inst;
    EXPECT_TRUE(n->is_unbounded) << inst;
  }
  for (std::string_view inst : {"d", "gd"}) {
    const RtlirParamDecl* n = ParamOfChild(top, inst, "N");
    ASSERT_NE(n, nullptr) << inst;
    EXPECT_FALSE(n->is_unbounded) << inst;
    EXPECT_EQ(n->resolved_value, 5) << inst;
  }
  const RtlirModule* h = ChildNamed(top, "h");
  const RtlirModule* k = ChildNamed(top, "k");
  ASSERT_NE(h, nullptr);
  ASSERT_NE(k, nullptr);
  const RtlirParamDecl* h_leaf = ParamOfChild(h, "leaf", "N");
  const RtlirParamDecl* k_leaf = ParamOfChild(k, "leaf", "N");
  ASSERT_NE(h_leaf, nullptr);
  ASSERT_NE(k_leaf, nullptr);
  EXPECT_TRUE(h_leaf->is_unbounded);
  EXPECT_FALSE(k_leaf->is_unbounded);
  EXPECT_EQ(k_leaf->resolved_value, 5);
}

TEST(DollarConstantElaboration,
     ConfigurationOverrideNamingTheParentsDollarParameterPassesDollarOn) {
  ElabFixture f;
  auto* design =
      ConfigElab(f,
                 "module s #(parameter int N = 4, parameter int K = 4);\n"
                 "endmodule\n"
                 "module top;\n"
                 "  parameter int P = $;\n"
                 "  parameter int Q = 5;\n"
                 "  s u();\n"
                 "endmodule\n"
                 "config c;\n"
                 "  design top;\n"
                 "  instance top.u use #(.N(P), .K(Q));\n"
                 "endconfig\n");
  ASSERT_NE(design, nullptr);
  ASSERT_FALSE(design->top_modules.empty());
  ASSERT_FALSE(design->top_modules[0]->children.empty());
  EXPECT_FALSE(f.has_errors);
  const RtlirModule* u = design->top_modules[0]->children[0].resolved;
  ASSERT_NE(u, nullptr);
  bool n_unbounded = false;
  bool k_unbounded = true;
  for (const auto& p : u->params) {
    if (p.name == "N") n_unbounded = p.is_unbounded;
    if (p.name == "K") k_unbounded = p.is_unbounded;
  }
  EXPECT_TRUE(n_unbounded);
  EXPECT_FALSE(k_unbounded);
  EXPECT_EQ(ResolvedParam(u, "K"), 5);
}

TEST(DollarConstantElaboration,
     ConfigurationOverridePassesDollarOnToAnInstanceInAGenerateBlock) {
  ElabFixture f;
  auto* design =
      ConfigElab(f,
                 "module s #(parameter int N = 4, parameter int K = 4);\n"
                 "endmodule\n"
                 "module top;\n"
                 "  parameter int P = $;\n"
                 "  parameter int Q = 5;\n"
                 "  if (1) begin : g\n"
                 "    s u();\n"
                 "  end\n"
                 "endmodule\n"
                 "config c;\n"
                 "  design top;\n"
                 "  cell s use #(.N(P), .K(Q));\n"
                 "endconfig\n");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const RtlirModule* top = design->top_modules[0];
  const RtlirParamDecl* n = ParamOfChild(top, "u", "N");
  const RtlirParamDecl* k = ParamOfChild(top, "u", "K");
  ASSERT_NE(n, nullptr);
  ASSERT_NE(k, nullptr);
  EXPECT_TRUE(n->is_unbounded);
  EXPECT_FALSE(k->is_unbounded);
  EXPECT_EQ(k->resolved_value, 5);
}

}  // namespace
