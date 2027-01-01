#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

void ExpectOutput(const std::string& source, const std::string& output) {
  SCOPED_TRACE(source);
  SimFixture f;
  EXPECT_EQ(RunCapture(source, f), output);
  EXPECT_FALSE(f.has_errors);
}

TEST(PropertyBehindAnElementsHandleSim,
     AMemberOfItsArraysElementIsReadAndWritten) {
  ExpectOutput(R"(class C;
  typedef struct packed { bit [3:0] a; bit [3:0] b; } p_t;
  typedef struct { p_t p; int n; } d_t;
  d_t m;
  p_t k [2];
endclass
module t;
  C h [2];
  initial begin
    h[0] = new;
    h[0].k[1] = 8'h34;
    h[0].k[0].b = 7;
    $display("%0h %0h, %0h %h", h[0].k[1].a, h[0].k[1].b, h[0].k[0].b,
        h[0].k[0]);
  end
endmodule
)",
               "3 4, 7 07\n");
  ExpectOutput(R"(class C;
  typedef struct packed { bit [3:0] a; bit [3:0] b; } p_t;
  typedef struct { p_t p; int n; } d_t;
  d_t m;
  p_t k [2];
endclass
module t;
  C q [$];
  C c;
  initial begin
    c = new;
    q.push_back(c);
    q[0].k[1] = 8'h34;
    q[0].k[0].b = 7;
    $display("%0h %0h, %0h %h", q[0].k[1].a, q[0].k[1].b, q[0].k[0].b,
        q[0].k[0]);
  end
endmodule
)",
               "3 4, 7 07\n");
  ExpectOutput(R"(class C;
  typedef struct packed { bit [3:0] a; bit [3:0] b; } p_t;
  typedef struct { p_t p; int n; } d_t;
  d_t m;
  p_t k [2];
endclass
module t;
  C d [];
  initial begin
    d = new[2];
    d[1] = new;
    d[1].k[1] = 8'h34;
    d[1].k[0].b = 7;
    $display("%0h %0h, %0h %h", d[1].k[1].a, d[1].k[1].b, d[1].k[0].b,
        d[1].k[0]);
  end
endmodule
)",
               "3 4, 7 07\n");
  ExpectOutput(R"(class C;
  typedef struct packed { bit [3:0] a; bit [3:0] b; } p_t;
  typedef struct { p_t p; int n; } d_t;
  d_t m;
  p_t k [2];
endclass
module t;
  C s [string];
  initial begin
    s["x"] = new;
    s["x"].k[1] = 8'h34;
    s["x"].k[0].b = 7;
    $display("%0h %0h, %0h %h", s["x"].k[1].a, s["x"].k[1].b, s["x"].k[0].b,
        s["x"].k[0]);
  end
endmodule
)",
               "3 4, 7 07\n");
}

TEST(PropertyBehindAnElementsHandleSim, ADefaultThatIsItsMemberIsGivenWhole) {
  ExpectOutput(R"(class C;
  typedef struct packed { bit [3:0] a; bit [3:0] b; } p_t;
  typedef struct { p_t p; int n; } d_t;
  d_t m;
  p_t k [2];
endclass
module t;
  C h [2];
  C::d_t w;
  initial begin
    h[0] = new;
    h[0].m.p = 8'h25;
    w = '{default: h[0].m.p};
    $display("%0h %0h %0h", w.p.a, w.p.b, w.n);
  end
endmodule
)",
               "2 5 25\n");
  ExpectOutput(R"(class C;
  typedef struct packed { bit [3:0] a; bit [3:0] b; } p_t;
  typedef struct { p_t p; int n; } d_t;
  d_t m;
  p_t k [2];
endclass
module t;
  C q [$];
  C c;
  C::d_t w;
  initial begin
    c = new;
    q.push_back(c);
    q[0].m.p = 8'h25;
    w = '{default: q[0].m.p};
    $display("%0h %0h %0h", w.p.a, w.p.b, w.n);
  end
endmodule
)",
               "2 5 25\n");
  ExpectOutput(R"(class C;
  typedef struct packed { bit [3:0] a; bit [3:0] b; } p_t;
  typedef struct { p_t p; int n; } d_t;
  d_t m;
  p_t k [2];
endclass
module t;
  C d [];
  C::d_t w;
  initial begin
    d = new[2];
    d[1] = new;
    d[1].m.p = 8'h25;
    w = '{default: d[1].m.p};
    $display("%0h %0h %0h", w.p.a, w.p.b, w.n);
  end
endmodule
)",
               "2 5 25\n");
  ExpectOutput(R"(class C;
  typedef struct packed { bit [3:0] a; bit [3:0] b; } p_t;
  typedef struct { p_t p; int n; } d_t;
  d_t m;
  p_t k [2];
endclass
module t;
  C s [string];
  C::d_t w;
  initial begin
    s["x"] = new;
    s["x"].m.p = 8'h25;
    w = '{default: s["x"].m.p};
    $display("%0h %0h %0h", w.p.a, w.p.b, w.n);
  end
endmodule
)",
               "2 5 25\n");
}

TEST(PropertyBehindAnElementsHandleSim, AVariablesHandleGivesBothToo) {
  ExpectOutput(R"(class C;
  typedef struct packed { bit [3:0] a; bit [3:0] b; } p_t;
  typedef struct { p_t p; int n; } d_t;
  d_t m;
  p_t k [2];
endclass
module t;
  C c;
  initial begin
    c = new;
    c.k[1] = 8'h34;
    c.k[0].b = 7;
    $display("%0h %0h, %0h %h", c.k[1].a, c.k[1].b, c.k[0].b, c.k[0]);
  end
endmodule
)",
               "3 4, 7 07\n");
  ExpectOutput(R"(class C;
  typedef struct packed { bit [3:0] a; bit [3:0] b; } p_t;
  typedef struct { p_t p; int n; } d_t;
  d_t m;
  p_t k [2];
endclass
module t;
  C c;
  C::d_t w;
  initial begin
    c = new;
    c.m.p = 8'h25;
    w = '{default: c.m.p};
    $display("%0h %0h %0h", w.p.a, w.p.b, w.n);
  end
endmodule
)",
               "2 5 25\n");
}

TEST(PropertyBehindAnElementsHandleSim,
     AQueueOfTheObjectAStructureHoldsBehindTwoHandles) {
  ExpectOutput(R"(class C;
  int past [$] = '{4, 6};
endclass
typedef struct { C h; byte n; } cell_t;
typedef struct { cell_t c; } box_t;
class H;
  box_t st;
endclass
class K;
  H h;
endclass
module t;
  K k;
  C a, b;
  initial begin
    a = new;
    b = new;
    k = new;
    k.h = new;
    k.h.st.c.h = a;
    k.h.st.c.h.past.push_back(7);
    k.h.st.c.h.past[0] = 9;
    $display("%0d %0d %0d, %0d", k.h.st.c.h.past.size(), a.past[2], a.past[0],
        b.past.size());
  end
endmodule
)",
               "3 7 9, 2\n");
}

}  // namespace
