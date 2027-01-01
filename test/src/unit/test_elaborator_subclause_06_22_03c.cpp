#include <gtest/gtest.h>

#include "helpers_unlike_structures.h"

namespace {

TEST(SpecializationArgumentElaboration,
     AnArgumentHasTheValueItsParameterHolds) {
  ExpectUnlikeStructuresAt(R"(class c_t #(logic [3:0] K = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  c_t #(1) x;
  c_t #(17) y;
  c_t #(18) z;
  c_t#(33)::u_t v;
  initial begin
    x = new;
    y = new;
    z = new;
    x.u = y.u;
    y.u = x.u;
    v = y.u;
    v = x.u;
    x.u = z.u;
    v = z.u;
  end
endmodule
)",
                           {18, 19});
  ExpectUnlikeStructuresAt(R"(typedef logic [1:0] two_t;
class c_t #(two_t K = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
class d_t #(type T = int, T K = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  c_t #(1) a;
  c_t #(5) b;
  c_t #(6) c;
  d_t #(byte, 1) d;
  d_t #(byte, 257) e;
  d_t #(byte, 258) g;
  d_t#(byte, -255)::u_t v;
  initial begin
    a = new;
    b = new;
    c = new;
    d = new;
    e = new;
    g = new;
    a.u = b.u;
    d.u = e.u;
    v = e.u;
    a.u = c.u;
    d.u = g.u;
    v = g.u;
  end
endmodule
)",
                           {28, 29, 30});
}

TEST(SpecializationArgumentElaboration, AnArgumentGivesItsParameterAType) {
  ExpectUnlikeStructuresAt(R"(class c_t #(K = 1);
  typedef struct { int a; } u_t;
  u_t u;
endclass
class d_t #(parameter signed K = 1);
  typedef struct { int a; } u_t;
  u_t u;
endclass
class e_t #(logic [7:0] K = 1);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  c_t #(8'd1) a;
  c_t #(8'h01) b;
  c_t #(16'd1) c;
  c_t #(1.0) r;
  d_t #(8'sd1) d;
  d_t #(8'sh01) e;
  d_t #(16'sd1) f;
  e_t #(8'd1) g;
  e_t #(16'd1) h;
  initial begin
    a = new;
    b = new;
    c = new;
    r = new;
    d = new;
    e = new;
    f = new;
    g = new;
    h = new;
    a.u = b.u;
    d.u = e.u;
    g.u = h.u;
    a.u = c.u;
    a.u = r.u;
    d.u = f.u;
  end
endmodule
)",
                           {36, 37, 38});
  ExpectUnlikeStructuresAt(R"(class c_t #(K = 1);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  c_t#(8'd1)::u_t a;
  c_t#(8'h01)::u_t b;
  c_t#(16'd1)::u_t c;
  c_t #(8'd1) d;
  initial begin
    d = new;
    a = b;
    a = d.u;
    a = c;
    c = d.u;
  end
endmodule
)",
                           {14, 15});
}

TEST(SpecializationArgumentElaboration, ValuesThatDifferAbove64BitsAreTwo) {
  ExpectUnlikeStructuresAt(R"(class w_t #(logic [127:0] K = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
class s_t #(string S = "");
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  w_t #(128'h1_0000_0000_0000_0005) a;
  w_t #(128'h1_0000_0000_0000_0005) b;
  w_t #(128'h2_0000_0000_0000_0005) c;
  w_t#(128'h1_0000_0000_0000_0005)::u_t v;
  w_t#(128'h2_0000_0000_0000_0005)::u_t w;
  s_t #("one_abcdefgh") d;
  s_t #("one_abcdefgh") e;
  s_t #("two_abcdefgh") f;
  s_t#("one_abcdefgh")::u_t x;
  s_t#("two_abcdefgh")::u_t y;
  initial begin
    a = new;
    b = new;
    c = new;
    d = new;
    e = new;
    f = new;
    a.u = b.u;
    v = a.u;
    w = c.u;
    d.u = e.u;
    x = d.u;
    y = f.u;
    a.u = c.u;
    v = c.u;
    v = w;
    d.u = f.u;
    x = f.u;
    x = y;
  end
endmodule
)",
                           {33, 34, 35, 36, 37, 38});
}

TEST(SpecializationArgumentElaboration, AFunctionsResultIsTheArgumentsValue) {
  ExpectUnlikeStructuresAt(R"(class c_t #(int K = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  function automatic int one();
    return 1;
  endfunction
  c_t #(1) x;
  c_t #(one()) y;
  c_t #(one() + 1) z;
  c_t#(1)::u_t v;
  initial begin
    x = new;
    y = new;
    z = new;
    x.u = y.u;
    y.u = x.u;
    v = y.u;
    x.u = z.u;
    z.u = x.u;
    v = z.u;
  end
endmodule
)",
                           {20, 21, 22});
  ExpectUnlikeStructuresAt(R"(package p;
  function automatic int two(int k);
    return k * 2;
  endfunction
endpackage
function automatic int next(int k);
  return k + 1;
endfunction
class c_t #(int K = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  import p::*;
  localparam int N = 2;
  c_t #(4) x;
  c_t #(p::two(N)) y;
  c_t #(two(N)) z;
  c_t #(next(N + 1)) w;
  c_t #(next(N)) o;
  initial begin
    x = new;
    y = new;
    z = new;
    w = new;
    o = new;
    x.u = y.u;
    x.u = z.u;
    x.u = w.u;
    z.u = y.u;
    x.u = o.u;
    y.u = o.u;
    z.u = o.u;
    w.u = o.u;
  end
endmodule
)",
                           {31, 32, 33, 34});
}

TEST(SpecializationArgumentElaboration,
     AGenerateBlocksParameterIsTheArgumentsValue) {
  ExpectUnlikeStructuresAt(R"(class c_t #(int N = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  c_t #(1) x;
  c_t #(2) y;
  if (1) begin : g
    localparam int L = 1;
    c_t #(L) v;
    c_t #(L + 1) w;
    initial begin
      v = new;
      w = new;
      x = new;
      y = new;
      v.u = x.u;
      w.u = y.u;
      v.u = y.u;
      w.u = x.u;
      v.u = w.u;
    end
  end
endmodule
)",
                           {19, 20, 21});
}

TEST(SpecializationArgumentElaboration, RealAndStringValuesAreTold) {
  ExpectUnlikeStructuresAt(R"(class r_t #(real R = 0.5);
  typedef struct { int a; } u_t;
  u_t u;
endclass
class s_t #(string S = "a");
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  r_t #(1.5) a, b;
  r_t #(1.75) c;
  s_t #("ab") d, e;
  s_t #("ac") f;
  r_t#(1.5)::u_t v;
  s_t#("ab")::u_t w;
  initial begin
    a = new;
    b = new;
    c = new;
    d = new;
    e = new;
    f = new;
    a.u = b.u;
    d.u = e.u;
    v = a.u;
    w = d.u;
    a.u = c.u;
    d.u = f.u;
    v = c.u;
    w = f.u;
  end
endmodule
)",
                           {27, 28, 29, 30});
  ExpectUnlikeStructuresAt(R"(class r_t #(real R = 0.5);
  typedef struct { int a; } u_t;
  u_t u;
endclass
class s_t #(shortreal R = 0.5);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  parameter real P = 1.5;
  function automatic real half(real r);
    return r / 2.0;
  endfunction
  r_t #(1) a;
  r_t #(1.0) b;
  r_t #(P) c;
  r_t #(1.5) d;
  r_t #(half(3.0)) e;
  r_t #(P + 0.25) f;
  s_t #(0.1) g;
  s_t #(0.1 + 1.0e-12) h;
  s_t #(0.2) i;
  initial begin
    a = new;
    b = new;
    c = new;
    d = new;
    e = new;
    f = new;
    g = new;
    h = new;
    i = new;
    a.u = b.u;
    c.u = d.u;
    d.u = e.u;
    g.u = h.u;
    a.u = c.u;
    d.u = f.u;
    e.u = f.u;
    g.u = i.u;
  end
endmodule
)",
                           {37, 38, 39, 40});
}

TEST(SpecializationArgumentElaboration, EachKindOfConstantIsTheArgumentsValue) {
  ExpectUnlikeStructuresAt(R"(package p;
  parameter int K = 3;
  typedef enum int { LOW = 3, HIGH = 4 } e_t;
endpackage
class c_t #(int N = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  import p::*;
  c_t #(3) x;
  c_t #(p::K) a;
  c_t #(K) b;
  c_t #(LOW) c;
  c_t #(HIGH) d;
  c_t #($clog2(8)) g;
  c_t #($bits(byte)) h;
  c_t #(p::K + 1) i;
  initial begin
    x = new;
    a = new;
    b = new;
    c = new;
    d = new;
    g = new;
    h = new;
    i = new;
    x.u = a.u;
    x.u = b.u;
    x.u = c.u;
    x.u = g.u;
    d.u = i.u;
    x.u = d.u;
    x.u = h.u;
    x.u = i.u;
  end
endmodule
)",
                           {33, 34, 35});
}

TEST(SpecializationArgumentElaboration,
     DISABLED_AConstantOfAnotherClassIsTheArgumentsValue) {
  ExpectUnlikeStructuresAt(R"(class k_t #(int A = 0);
  localparam int B = A + 1;
endclass
class c_t #(int N = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  c_t #(3) x;
  c_t #(k_t#(2)::B) e;
  c_t #(k_t#(3)::B) f;
  c_t #(0) z;
  initial begin
    x = new;
    e = new;
    f = new;
    z = new;
    x.u = e.u;
    x.u = f.u;
    e.u = f.u;
    z.u = e.u;
  end
endmodule
)",
                           {19, 20, 21});
}

TEST(SpecializationArgumentElaboration,
     DISABLED_ALoopIndexIsTheArgumentsValue) {
  ExpectUnlikeStructuresAt(R"(class c_t #(int N = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  c_t #(1) x;
  for (genvar i = 1; i < 3; i++) begin : h
    c_t #(i) v;
    initial v = new;
  end
  initial begin
    #1 x = new;
    x.u = h[1].v.u;
    h[1].v.u = x.u;
    x.u = h[2].v.u;
    h[2].v.u = h[1].v.u;
  end
endmodule
)",
                           {15, 16});
}

TEST(SpecializationArgumentElaboration, ANamedTypeArgumentIsTheTypeItNames) {
  ExpectUnlikeStructuresAt(R"(typedef byte b_t;
typedef byte d_t;
typedef int i_t;
class c_t #(type T = int);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  c_t#(b_t)::u_t v;
  c_t#(d_t)::u_t w;
  c_t#(i_t)::u_t x;
  c_t#(int)::u_t y;
  c_t #(b_t) h;
  initial begin
    h = new;
    v = w;
    x = y;
    y = x;
    v = h.u;
    v = x;
    y = v;
    v = y;
    x = h.u;
  end
endmodule
)",
                           {20, 21, 22, 23});
  ExpectUnlikeStructuresAt(R"(class a_t;
endclass
class b_t;
endclass
typedef a_t n_t;
class c_t #(type T = a_t);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  c_t #(a_t) x;
  c_t #(n_t) y;
  c_t #(b_t) z;
  c_t#(a_t)::u_t v;
  c_t#(b_t)::u_t w;
  initial begin
    x = new;
    y = new;
    z = new;
    x.u = y.u;
    v = x.u;
    v = y.u;
    w = z.u;
    x.u = z.u;
    v = z.u;
    w = y.u;
    v = w;
  end
endmodule
)",
                           {24, 25, 26, 27});
}

TEST(SpecializationArgumentElaboration,
     TypeArgumentsAreToldByWhetherTheyMatch) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  typedef bit signed [7:0] byte_t;
  typedef logic [3:0] nib_t;
  c_t #(byte) a;
  c_t #(byte_t) b;
  c_t #(bit signed [7:0]) c;
  c_t #(byte signed) d;
  c_t #(bit signed [0:7]) e;
  c_t #(logic [3:0]) f;
  c_t #(reg [3:0]) g;
  c_t #(nib_t) h;
  c_t #(nib_t [1:0]) i;
  c_t #(logic [1:0][3:0]) j;
  c_t #(logic [7:0]) k;
  c_t#(byte)::u_t v;
  initial begin
    a = new;
    b = new;
    c = new;
    d = new;
    e = new;
    f = new;
    g = new;
    h = new;
    i = new;
    j = new;
    k = new;
    a.u = b.u;
    a.u = c.u;
    a.u = d.u;
    v = b.u;
    v = c.u;
    f.u = g.u;
    f.u = h.u;
    i.u = j.u;
    a.u = e.u;
    b.u = e.u;
    v = e.u;
    f.u = a.u;
    h.u = i.u;
    i.u = k.u;
    j.u = k.u;
  end
endmodule
)",
                           {40, 41, 42, 43, 44, 45, 46});
  ExpectUnlikeStructuresAt(R"(interface a_if;
  int v;
endinterface
interface b_if;
  int v;
endinterface
class c_t #(type T = int);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  c_t #(virtual a_if) a;
  c_t #(virtual a_if) b;
  c_t #(virtual b_if) c;
  c_t #(mailbox) d;
  c_t #(mailbox) e;
  c_t #(semaphore) f;
  c_t #(int) g;
  c_t #(string) h;
  c_t #(real) i;
  c_t #(realtime) j;
  initial begin
    a = new;
    b = new;
    c = new;
    d = new;
    e = new;
    f = new;
    g = new;
    h = new;
    i = new;
    j = new;
    a.u = b.u;
    d.u = e.u;
    i.u = j.u;
    a.u = c.u;
    d.u = f.u;
    d.u = g.u;
    g.u = f.u;
    g.u = h.u;
    h.u = i.u;
    a.u = g.u;
  end
endmodule
)",
                           {36, 37, 38, 39, 40, 41, 42});
}

TEST(SpecializationArgumentElaboration,
     ARangeIsReadWhereTheTypeArgumentIsWritten) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  parameter int W = 8;
  typedef logic [W-1:0] w_t;
  c_t #(logic [W-1:0]) x;
  c_t #(logic [7:0]) y;
  c_t #(w_t) z;
  c_t #(logic [8:0]) o;
  c_t#(w_t)::u_t v;
  initial begin
    x = new;
    y = new;
    z = new;
    o = new;
    x.u = y.u;
    x.u = z.u;
    y.u = z.u;
    v = y.u;
    v = z.u;
    x.u = o.u;
    z.u = o.u;
    v = o.u;
  end
endmodule
)",
                           {23, 24, 25});
}

TEST(SpecializationArgumentElaboration,
     ADeclaredTypeArgumentIsToldByItsDeclaration) {
  ExpectUnlikeStructuresAt(R"(class d_t #(int K = 0);
endclass
class c_t #(type T = int);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  typedef d_t #(1) n_t;
  c_t #(d_t #(1)) x;
  c_t #(d_t #(1)) y;
  c_t #(n_t) z;
  c_t #(d_t #(2)) o;
  c_t#(d_t #(1))::u_t v;
  c_t#(d_t #(2))::u_t w;
  initial begin
    x = new;
    y = new;
    z = new;
    o = new;
    x.u = y.u;
    x.u = z.u;
    v = x.u;
    v = z.u;
    w = o.u;
    x.u = o.u;
    z.u = o.u;
    v = o.u;
    w = z.u;
    v = w;
  end
endmodule
)",
                           {25, 26, 27, 28, 29});
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } u_t;
  u_t u;
endclass
class k_t #(int K = 0);
  typedef struct { int a; } i_t;
endclass
module t;
  typedef struct { int a; } s_t;
  typedef struct { int a; } r_t;
  typedef s_t q_t;
  c_t #(s_t) x;
  c_t #(q_t) y;
  c_t #(r_t) o;
  c_t #(k_t#(1)::i_t) f;
  c_t #(k_t#(1)::i_t) g;
  c_t #(k_t#(2)::i_t) h;
  c_t#(s_t)::u_t v;
  initial begin
    x = new;
    y = new;
    o = new;
    f = new;
    g = new;
    h = new;
    x.u = y.u;
    v = x.u;
    v = y.u;
    f.u = g.u;
    x.u = o.u;
    y.u = o.u;
    v = o.u;
    f.u = h.u;
    x.u = f.u;
  end
endmodule
)",
                           {30, 31, 32, 33, 34});
  ExpectUnlikeStructuresAt(R"(package p;
  class a_t;
  endclass
  typedef a_t n_t;
endpackage
class c_t #(type T = int);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  import p::n_t;
  class a_t;
  endclass
  c_t #(p::a_t) x;
  c_t #(n_t) y;
  c_t #(a_t) o;
  c_t#(p::a_t)::u_t v;
  c_t#(n_t)::u_t w;
  c_t#(a_t)::u_t r;
  initial begin
    x = new;
    y = new;
    o = new;
    x.u = y.u;
    v = w;
    v = y.u;
    w = x.u;
    r = o.u;
    x.u = o.u;
    y.u = o.u;
    v = r;
    w = r;
    w = o.u;
    r = y.u;
  end
endmodule
)",
                           {29, 30, 31, 32, 33, 34});
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } u_t;
  u_t u;
endclass
class d_t #(type U = int);
  c_t #(U) x;
  c_t #(byte) y;
  function new();
    x = new;
    y = new;
  endfunction
  function void mix();
    x.u = y.u;
  endfunction
endclass
class e_t #(type U = int);
  c_t #(U) x;
  c_t #(byte) y;
  function new();
    x = new;
    y = new;
  endfunction
  function void mix();
    x.u = y.u;
  endfunction
endclass
module t;
  d_t #(int) d;
  e_t #(byte) e;
  initial begin
    d = new;
    e = new;
    e.mix();
    e.x.u = e.y.u;
    d.x.u = e.y.u;
    d.y.u = e.x.u;
  end
endmodule
)",
                           {13, 35});
}

TEST(SpecializationArgumentElaboration,
     UnpackedArraysAreToldByTheirKindAndBounds) {
  ExpectUnlikeStructuresAt(R"(class c_t #(type T = int);
  typedef struct { int a; } u_t;
  u_t u;
endclass
module t;
  localparam int N = 4;
  typedef int dynamic_t[];
  typedef int other_dynamic_t[];
  typedef int queue_t[$];
  typedef int four_t[4];
  typedef int n_t[N];
  typedef int up_t[0:3];
  typedef int down_t[3:0];
  typedef int eight_t[8];
  typedef int by_int_t[int];
  typedef int by_string_t[string];
  typedef byte bytes_t[4];
  typedef four_t again_t;
  c_t #(dynamic_t) a = new;
  c_t #(other_dynamic_t) b = new;
  c_t #(queue_t) c = new;
  c_t #(four_t) d = new;
  c_t #(n_t) e = new;
  c_t #(up_t) f = new;
  c_t #(down_t) g = new;
  c_t #(eight_t) h = new;
  c_t #(by_int_t) i = new;
  c_t #(by_string_t) j = new;
  c_t #(bytes_t) k = new;
  c_t #(again_t) l = new;
  initial begin
    a.u = b.u;
    d.u = e.u;
    d.u = f.u;
    d.u = l.u;
    a.u = c.u;
    d.u = g.u;
    d.u = h.u;
    i.u = j.u;
    a.u = i.u;
    d.u = k.u;
    a.u = d.u;
  end
endmodule
)",
                           {36, 37, 38, 39, 40, 41, 42});
}

}  // namespace
