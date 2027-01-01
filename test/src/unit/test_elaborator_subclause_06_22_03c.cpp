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

}  // namespace
