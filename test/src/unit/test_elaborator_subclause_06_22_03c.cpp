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

}  // namespace
