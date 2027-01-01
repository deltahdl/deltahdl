#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

void ExpectUnlikeStructuresAt(const std::string& source,
                              const std::vector<uint32_t>& lines,
                              uint32_t of_two_instances = 0) {
  SCOPED_TRACE(source);
  ElabFixture f;
  ElaborateSrc(source, f, "t");
  EXPECT_EQ(f.diag.ErrorCount(),
            lines.size() + (of_two_instances == 0 ? 0U : 1U));
  for (const uint32_t kLine : lines) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "assignment between non-equivalent aggregate types", kLine, "6.22.2"))
        << kLine;
  }
  EXPECT_TRUE(of_two_instances == 0 ||
              ReportedError(f.diag.Diagnostics(),
                            "have types the instances 'i' and 'j' each declare",
                            of_two_instances, "6.22"));
}

TEST(StructureAssignmentElaboration,
     MembersAndElementsOfAnotherTypeAreReported) {
  ExpectUnlikeStructuresAt(
      R"(module t;
  typedef struct { logic [3:0] a; int n; } u_t;
  typedef struct { logic [3:0] a; int n; } w_t;
  typedef struct { u_t u; w_t w; u_t uk [2]; w_t wk [2]; } s_t;
  typedef union { u_t u; w_t w; } un_t;
  u_t u, uk [2], ud [], uq [$], ua [int];
  w_t w, wk [2], wd [], wq [$], wa [int];
  s_t s, sk [2];
  un_t un;
  initial begin
    ud = new[2]; wd = new[2]; uq.push_back(u); wq.push_back(w); ua[3] = u; wa[3] = w;
    s.u = w;
    u = s.w;
    s.u = s.w;
    uk[1] = w;
    u = wk[1];
    ud[0] = w;
    u = wd[0];
    uq[0] = w;
    u = wq[0];
    ua[3] = w;
    u = wa[3];
    un.u = w;
    u = un.w;
    s.uk[1] = w;
    u = s.wk[1];
    sk[1].u = w;
    u = sk[1].w;
  end
endmodule
)",
      {12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28});
  ExpectUnlikeStructuresAt(R"(module t;
  typedef struct { logic [3:0] a; int n; } u_t;
  typedef struct { logic [3:0] a; int n; } w_t;
  typedef struct { u_t u; w_t w; u_t uk [2]; w_t wk [2]; } s_t;
  typedef union { u_t u; w_t w; } un_t;
  u_t u, uk [2], ud [], uq [$], ua [int];
  w_t w, wk [2], wd [], wq [$], wa [int];
  s_t s, sk [2];
  un_t un;
  initial begin
    ud = new[2]; wd = new[2]; uq.push_back(u); wq.push_back(w); ua[3] = u; wa[3] = w;
    s.u = u;
    u = s.u;
    s.w = s.w;
    uk[1] = u;
    u = uk[1];
    ud[0] = u;
    u = ud[0];
    uq[0] = u;
    u = uq[0];
    ua[3] = u;
    u = ua[3];
    un.u = u;
    u = un.u;
    s.uk[1] = u;
    w = s.wk[1];
    sk[1].u = u;
    w = sk[1].w;
    $display("ok");
  end
endmodule
)",
                           {});
}

TEST(StructureAssignmentElaboration, PropertiesOfAnotherTypeAreReported) {
  ExpectUnlikeStructuresAt(R"(module t;
  typedef struct { logic [3:0] a; int n; } u_t;
  typedef struct { logic [3:0] a; int n; } w_t;
  typedef struct { u_t u; w_t w; u_t uk [2]; w_t wk [2]; } s_t;
  typedef union { u_t u; w_t w; } un_t;
  class c_t;
    u_t u, uk [2];
    w_t w, wk [2];
    s_t s;
    static u_t su;
    static w_t sw;
  endclass
  u_t u;
  w_t w;
  c_t c, ck [2];
  initial begin
    c = new;
    ck[1] = c;
    c.u = w;
    u = c.w;
    c.u = c.w;
    ck[1].u = w;
    u = ck[1].w;
    c_t::su = w;
    u = c_t::sw;
    c.uk[1] = w;
    u = c.wk[1];
    c.s.u = w;
    u = c.s.w;
  end
endmodule
)",
                           {19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29});
  ExpectUnlikeStructuresAt(R"(module t;
  typedef struct { logic [3:0] a; int n; } u_t;
  typedef struct { logic [3:0] a; int n; } w_t;
  typedef struct { u_t u; w_t w; u_t uk [2]; w_t wk [2]; } s_t;
  typedef union { u_t u; w_t w; } un_t;
  class c_t;
    u_t u, uk [2];
    w_t w, wk [2];
    s_t s;
    static u_t su;
    static w_t sw;
  endclass
  u_t u;
  w_t w;
  c_t c, ck [2];
  initial begin
    c = new;
    ck[1] = c;
    c.u = u;
    u = c.u;
    c.w = c.w;
    ck[1].u = u;
    u = ck[1].u;
    c_t::su = u;
    u = c_t::su;
    c.uk[1] = u;
    w = c.wk[1];
    c.s.u = u;
    w = c.s.w;
    $display("ok");
  end
endmodule
)",
                           {});
}

TEST(StructureAssignmentElaboration,
     PropertiesOfTwoSpecializationsAreReported) {
  ExpectUnlikeStructuresAt(R"(class c_t #(int W = 4);
  typedef struct { logic [W-1:0] a; int n; } u_t;
  u_t u;
endclass
module t;
  c_t #(4) x, z;
  c_t #(8) y;
  initial begin
    x = new; y = new; z = new;
    z.u = x.u;
    x.u = y.u;
  end
endmodule
)",
                           {11});
  ExpectUnlikeStructuresAt(R"(class c_t #(int K = 4);
  typedef struct { logic [3:0] a; int n; } u_t;
  u_t u;
endclass
module t;
  c_t #(4) x, z;
  c_t #(8) y;
  initial begin
    x = new; y = new; z = new;
    z.u = x.u;
    x.u = y.u;
  end
endmodule
)",
                           {11});
  ExpectUnlikeStructuresAt(R"(class c_t #(int K = 0);
  typedef struct { int a; int b; } u_t;
  u_t u;
endclass
module t;
  localparam int W = 3;
  c_t #(W) x;
  c_t #(.K(W + 1)) y;
  c_t #(4) z;
  c_t d;
  c_t #(0) e;
  initial begin
    x = new;
    y = new;
    z = new;
    d = new;
    e = new;
    y.u = z.u;
    d.u = e.u;
    x.u = y.u;
    d.u = z.u;
  end
endmodule
)",
                           {20, 21});
  ExpectUnlikeStructuresAt(R"(class c_t #(int K = 0);
  typedef struct { int a; int b; } u_t;
  u_t u;
  function void take(c_t #(K) o);
    u = o.u;
  endfunction
endclass
function automatic void f(c_t #(1) x, c_t #(2) y, c_t #(1) z);
  x.u = z.u;
  x.u = y.u;
endfunction
module m #(int W = 5);
  c_t #(W) h;
endmodule
module t;
  localparam int W = 6;
  c_t #(5) o;
  c_t #(6) p;
  c_t #(7) q;
  m i ();
  class d_t #(type S = int);
    c_t #(6) a;
    function void g(c_t #(6) b, c_t #(7) c);
      a.u = b.u;
      a.u = c.u;
    endfunction
  endclass
  d_t d;
  if (1) begin : g
    localparam int L = 7;
    c_t #(W) v;
    c_t #(L) w;
    initial v.u = p.u;
    initial w.u = q.u;
    initial v.u = q.u;
  end
  initial i.h.u = o.u;
  initial i.h.u = p.u;
endmodule
)",
                           {10, 25, 35, 38});
  ExpectUnlikeStructuresAt(R"(class c_t #(int K = 0);
  typedef struct { int a; int b; } u_t;
endclass
module t;
  c_t#(1)::u_t v;
  c_t#(1)::u_t x = v;
  c_t#(2)::u_t w = v;
endmodule
)",
                           {7});
  ExpectUnlikeStructuresAt(R"(class c_t #(int K = 0);
  typedef struct { int a; int b; } u_t;
  u_t u;
  function void give(c_t #(K) o);
    o.u = u;
  endfunction
endclass
module m #(type T = int);
  T h, k;
  initial begin
    h = new;
    k = new;
    k.u = '{3, 4};
    h.u = k.u;
    k.u = '{5, 6};
    h.give(k);
    $display("%0d %0d", k.u.a, k.u.b);
  end
endmodule
module t;
  localparam int W = 3;
  m #(c_t #(W)) i ();
endmodule
)",
                           {});
  ExpectUnlikeStructuresAt(R"(class c_t #(int K = 0, type T = int);
  typedef struct { int a; int b; } u_t;
  u_t u;
  static u_t su;
  static function u_t make();
    u_t r;
    r.a = K;
    return r;
  endfunction
endclass
module t;
  c_t#(4)::u_t m;
  c_t#(4, byte)::u_t n;
  c_t #(4) x;
  c_t #(5) y;
  initial begin
    x = new;
    y = new;
    m = x.u;
    x.u = m;
    m = c_t#(4)::make();
    c_t#(4)::su = m;
    x.u = c_t#(.K(4))::su;
    m = y.u;
    y.u = m;
    n = x.u;
    x.u = n;
    m = c_t#(5)::make();
    c_t#(5)::su = m;
    c_t#(5)::su = c_t#(4)::make();
  end
endmodule
)",
                           {24, 25, 26, 27, 28, 29, 30});
  ExpectUnlikeStructuresAt(R"(typedef struct { int a; } s_t;
class d_t #(int K = 0);
  typedef struct { int b; } o_t;
endclass
class c_t #(int K = 0);
  typedef s_t x_t;
  typedef d_t#(3)::o_t y_t;
  x_t x;
  y_t y;
endclass
module t;
  c_t#(1)::x_t v;
  c_t#(2)::x_t w;
  c_t#(1)::y_t p;
  c_t#(2)::y_t q;
  d_t#(3)::o_t o;
  d_t#(4)::o_t r;
  c_t #(1) a;
  c_t #(2) b;
  initial begin
    a = new;
    b = new;
    v = w;
    a.x = b.x;
    a.x = w;
    p = q;
    p = o;
    a.y = b.y;
    a.y = o;
    a.y = r;
    r = q;
  end
endmodule
)",
                           {30, 31});
}

TEST(StructureAssignmentElaboration, ResultsOfAnotherTypeAreReported) {
  ExpectUnlikeStructuresAt(R"(module t;
  typedef struct { logic [3:0] a; int n; } u_t;
  typedef struct { logic [3:0] a; int n; } w_t;
  u_t u;
  w_t w, v;
  bit c;
  function automatic w_t fw();
    w_t r;
    return r;
  endfunction
  function automatic u_t fu();
    u_t r;
    return r;
  endfunction
  initial begin
    u = fw();
    u = c ? w : v;
  end
endmodule
)",
                           {16, 17});
  ExpectUnlikeStructuresAt(R"(module t;
  typedef struct { logic [3:0] a; int n; } u_t;
  typedef struct { logic [3:0] a; int n; } w_t;
  u_t u, x;
  w_t w;
  bit c;
  function automatic w_t fw();
    w_t r;
    return r;
  endfunction
  function automatic u_t fu();
    u_t r;
    return r;
  endfunction
  initial begin
    u = fu();
    w = fw();
    u = c ? x : u;
    $display("ok");
  end
endmodule
)",
                           {});
}

TEST(StructureAssignmentElaboration,
     VariablesOfInstancesAndPackagesAreReported) {
  ExpectUnlikeStructuresAt(R"(package p;
  typedef struct { logic [3:0] a; int n; } u_t;
  typedef struct { logic [3:0] a; int n; } w_t;
  u_t pu;
  w_t pw;
endpackage
module m;
  import p::*;
  u_t u;
  w_t w;
  typedef struct { int a; } own_t;
  own_t o;
endmodule
module t;
  import p::*;
  u_t u;
  w_t w;
  m i ();
  m j ();
  initial begin
    i.u = w;
    u = i.w;
    i.o = j.o;
    p::pu = w;
    u = p::pw;
  end
endmodule
)",
                           {21, 22, 24, 25}, 23);
  ExpectUnlikeStructuresAt(R"(package p;
  typedef struct { logic [3:0] a; int n; } u_t;
  typedef struct { logic [3:0] a; int n; } w_t;
  u_t pu;
  w_t pw;
endpackage
module m;
  import p::*;
  u_t u;
  w_t w;
  typedef struct { int a; } own_t;
  own_t o;
endmodule
module t;
  import p::*;
  u_t u;
  w_t w;
  m i ();
  m j ();
  initial begin
    i.u = u;
    w = i.w;
    i.u = j.u;
    p::pu = u;
    w = p::pw;
    $display("ok");
  end
endmodule
)",
                           {});
  ExpectUnlikeStructuresAt(R"(module m #(type T = int);
  typedef struct { int a; } own_t;
  own_t o, n;
  T v;
endmodule
module t;
  m #(byte) i ();
  m #(shortint) j ();
  initial i.o = i.n;
  initial i.o = j.o;
endmodule
)",
                           {}, 10);
  ExpectUnlikeStructuresAt(R"(package p;
  typedef struct { int a; } u_t;
  typedef struct { int a; } w_t;
endpackage
module m #(type T = int);
  p::u_t u;
  p::w_t w;
  T v;
  initial u = w;
endmodule
module t;
  m #(byte) i ();
  m #(shortint) j ();
endmodule
)",
                           {9});
}

TEST(StructureAssignmentElaboration, EachBodyOfAModuleIsRead) {
  ExpectUnlikeStructuresAt(R"(module t;
  typedef struct { logic [3:0] a; int n; } u_t;
  typedef struct { logic [3:0] a; int n; } w_t;
  typedef struct { u_t u; w_t w; } s_t;
  u_t u;
  w_t w;
  s_t s;
  task tk();
    u = w;
    u = s.w;
  endtask
  function automatic void fn(input s_t f);
    u = w;
    u = f.w;
  endfunction
  class c_t;
    u_t a;
    s_t b;
    function void g();
      a = w;
      a = b.w;
      this.a = b.w;
    endfunction
  endclass
  if (1) begin : g
    u_t z;
    initial z = w;
    initial #1 u = s.w;
  end
endmodule
)",
                           {9, 10, 13, 14, 20, 21, 22, 27, 28});
  ExpectUnlikeStructuresAt(R"(module t;
  typedef struct { logic [3:0] a; int n; } u_t;
  typedef struct { logic [3:0] a; int n; } w_t;
  typedef struct { u_t u; w_t w; } s_t;
  u_t u;
  w_t w;
  s_t s;
  task tk();
    u = u;
    u = s.u;
  endtask
  function automatic void fn(input s_t f);
    u = u;
    u = f.u;
  endfunction
  class c_t;
    u_t a;
    s_t b;
    function void g();
      a = u;
      a = b.u;
      this.a = b.u;
    endfunction
  endclass
  if (1) begin : g
    u_t z;
    initial z = u;
    initial #1 u = s.u;
  end
  initial #2 $display("ok");
endmodule
)",
                           {});
}

TEST(StructureAssignmentElaboration, PackagesAndTheUnitAreRead) {
  ExpectUnlikeStructuresAt(R"(package p;
  typedef struct { logic [3:0] a; int n; } u_t;
  typedef struct { logic [3:0] a; int n; } w_t;
  typedef struct { u_t u; w_t w; } s_t;
  function automatic void f(input s_t s, output u_t r);
    u_t u;
    w_t w;
    u = s.w;
    r = w;
  endfunction
  class c_t;
    u_t u;
    s_t s;
    function void g();
      u = s.w;
    endfunction
  endclass
endpackage
function automatic void f(input p::s_t s, output p::u_t r);
  r = s.w;
endfunction
class d_t;
  p::u_t u;
  p::s_t s;
  function void g();
    u = s.w;
  endfunction
endclass
module t;
endmodule
)",
                           {8, 9, 15, 20, 26});
  ExpectUnlikeStructuresAt(R"(package p;
  typedef struct { logic [3:0] a; int n; } u_t;
  typedef struct { logic [3:0] a; int n; } w_t;
  typedef struct { u_t u; w_t w; } s_t;
  function automatic void f(input s_t s, output u_t r);
    u_t u;
    w_t w;
    u = s.u;
    r = u;
  endfunction
  class c_t;
    u_t u;
    s_t s;
    function void g();
      u = s.u;
    endfunction
  endclass
endpackage
function automatic void f(input p::s_t s, output p::u_t r);
  r = s.u;
endfunction
class d_t;
  p::u_t u;
  p::s_t s;
  function void g();
    u = s.u;
  endfunction
endclass
module t;
  initial $display("ok");
endmodule
)",
                           {});
}

TEST(StructureAssignmentElaboration, TheVariablesOfABlockAreRead) {
  ExpectUnlikeStructuresAt(R"(module t;
  typedef struct { logic [3:0] a; int n; } u_t;
  typedef struct { logic [3:0] a; int n; } w_t;
  typedef struct { u_t u; w_t w; } s_t;
  u_t u;
  w_t w;
  s_t s;
  initial begin
    automatic w_t l;
    automatic u_t m = s.w;
    automatic u_t n = w;
    u = l;
    m = w;
  end
  initial begin
    typedef struct { logic [3:0] a; int n; } u_t;
    automatic u_t l;
    u = l;
  end
endmodule
)",
                           {10, 11, 12, 13, 18});
  ExpectUnlikeStructuresAt(R"(module t;
  typedef struct { logic [3:0] a; int n; } u_t;
  typedef struct { logic [3:0] a; int n; } w_t;
  typedef struct { u_t u; w_t w; } s_t;
  u_t u;
  w_t w;
  s_t s;
  initial begin
    automatic w_t l;
    automatic u_t m = s.u;
    automatic w_t n = w;
    w = l;
    m = u;
  end
  initial begin
    typedef w_t u_t;
    automatic u_t l;
    w = l;
    l = s.w;
    $display("ok");
  end
endmodule
)",
                           {});
}

TEST(StructureAssignmentElaboration, EachKindOfAssignmentIsRead) {
  ExpectUnlikeStructuresAt(R"(module t;
  typedef struct { logic [3:0] a; int n; } u_t;
  typedef struct { logic [3:0] a; int n; } w_t;
  typedef struct { u_t u; w_t w; } s_t;
  w_t w;
  s_t s;
  u_t x;
  assign x = s.w;
  u_t y = s.w;
  initial s.u <= w;
endmodule
)",
                           {8, 9, 10});
  ExpectUnlikeStructuresAt(R"(module t;
  typedef struct { logic [3:0] a; int n; } u_t;
  typedef struct { logic [3:0] a; int n; } w_t;
  typedef struct { u_t u; w_t w; } s_t;
  u_t u;
  s_t s;
  u_t x;
  assign x = s.u;
  u_t y = s.u;
  initial s.u <= u;
  initial #1 $display("ok");
endmodule
)",
                           {});
}

TEST(StructureAssignmentElaboration, SoftUnionsArePacked) {
  ExpectUnlikeStructuresAt(R"(module t;
  typedef union soft { logic [7:0] a; logic [3:0] b; } s_t;
  typedef union soft { logic [7:0] c; logic [1:0] d; } r_t;
  s_t s;
  r_t r;
  initial begin
    r.c = 8'h25;
    s = r;
    $display("%h", s.a);
  end
endmodule
)",
                           {});
}

TEST(StructureAssignmentElaboration, TheReportNamesBothTypes) {
  struct Reported {
    const char* source;
    const char* message;
    uint32_t line;
  };
  const Reported kReported[] = {
      {R"(module t;
  typedef struct { logic [3:0] a; int n; } u_t;
  typedef struct { logic [3:0] a; int n; } w_t;
  typedef struct { u_t u; w_t w; } s_t;
  w_t w;
  s_t s;
  u_t x;
  assign x = s.w;
  u_t y = s.w;
  initial s.u <= w;
endmodule
)",
       "assignment between non-equivalent aggregate types 'u_t' and 'w_t'", 8},
      {R"(class c_t #(int K = 0);
  typedef struct { int a; int b; } u_t;
endclass
module t;
  c_t#(1)::u_t v;
  c_t#(1)::u_t x = v;
  c_t#(2)::u_t w = v;
endmodule
)",
       "assignment between non-equivalent aggregate types the type of 'w' and "
       "the type of 'v'",
       7},
      {R"(class c_t #(int K = 4);
  typedef struct { logic [3:0] a; int n; } u_t;
  u_t u;
endclass
module t;
  c_t #(4) x, z;
  c_t #(8) y;
  initial begin
    x = new; y = new; z = new;
    z.u = x.u;
    x.u = y.u;
  end
endmodule
)",
       "assignment between non-equivalent aggregate types the type of 'x.u' "
       "and the type of 'y.u'",
       11},
      {R"(module t;
  struct { int a; } x, z;
  struct { int a; } y;
  initial begin
    x = z;
    x = y;
  end
endmodule
)",
       "assignment between non-equivalent aggregate types the anonymous type "
       "of 'x' and the anonymous type of 'y'",
       6},
      {R"(class c_t #(int K = 0);
  typedef struct { int a; int b; } u_t;
endclass
module t;
  c_t#(1)::u_t v, x;
  c_t#(2)::u_t w;
  initial begin
    if (v == x) $display("same");
    if (v == w) $display("same");
  end
endmodule
)",
       "comparison of non-equivalent aggregate types the type of 'v' and the "
       "type of 'w'",
       9},
  };
  for (const Reported& each : kReported) {
    SCOPED_TRACE(each.source);
    ElabFixture f;
    ElaborateSrc(each.source, f, "t");
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(), each.message, each.line, "6.22.2"));
  }
}

}  // namespace
