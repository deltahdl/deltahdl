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

TEST(WholeStructureDefaultSim, AnElementOrAMemberTakesItWhole) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef struct { s_t in; int n; } o_t;
  function automatic s_t f(); return '{3, 6}; endfunction
  s_t src [2] = '{'{5, 8}, '{7, 9}};
  o_t o = '{'{2, 4}, 1};
  s_t w [2]; s_t x [2]; s_t y [2]; s_t z [2];
  initial begin
    w = '{default: s_t'{1, 4}};
    x = '{default: f()};
    y = '{default: src[1]};
    z = '{default: o.in};
    $display("%0d %0d, %0d %0d", w[1].a, w[1].b, x[1].a, x[1].b);
    $display("%0d %0d, %0d %0d", y[1].a, y[1].b, z[1].a, z[1].b);
  end
endmodule
)",
               "1 4, 3 6\n7 9, 2 4\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef struct { s_t in; int n; } o_t;
  function automatic s_t f(); return '{3, 6}; endfunction
  s_t src [2] = '{'{5, 8}, '{7, 9}};
  o_t o = '{'{2, 4}, 1};
  s_t w [2][2]; s_t x [2][2]; s_t y [2][2]; s_t z [2][2];
  initial begin
    w = '{default: s_t'{1, 4}};
    x = '{default: f()};
    y = '{default: src[1]};
    z = '{default: o.in};
    $display("%0d %0d, %0d %0d", w[1][0].a, w[1][0].b, x[1][0].a, x[1][0].b);
    $display("%0d %0d, %0d %0d", y[1][0].a, y[1][0].b, z[1][0].a, z[1][0].b);
  end
endmodule
)",
               "1 4, 3 6\n7 9, 2 4\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef struct { s_t in; int n; } o_t;
  function automatic s_t f(); return '{3, 6}; endfunction
  localparam s_t P = '{8, 1};
  s_t src [2] = '{'{5, 8}, '{7, 9}};
  o_t o = '{'{2, 4}, 1};
  o_t w, x, y, z, p;
  initial begin
    w = '{n: 0, default: s_t'{1, 4}};
    x = '{n: 0, default: f()};
    y = '{n: 0, default: src[1]};
    z = '{n: 0, default: o.in};
    p = '{n: 0, default: P};
    $display("%0d %0d, %0d %0d", w.in.a, w.in.b, x.in.a, x.in.b);
    $display("%0d %0d, %0d %0d", y.in.a, y.in.b, z.in.a, z.in.b);
    $display("%0d %0d", p.in.a, p.in.b);
  end
endmodule
)",
               "1 4, 3 6\n7 9, 2 4\n8 1\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  localparam s_t P = '{8, 1};
  s_t m [2];
  s_t n [2][2];
  initial begin
    m = '{default: P};
    n = '{default: P};
    $display("%0d %0d, %0d %0d", m[1].a, m[1].b, n[1][0].a, n[1][0].b);
  end
endmodule
)",
               "8 1, 8 1\n");
}

TEST(WholeStructureDefaultSim, AConditionalAndAQueuesElementAreTakenWhole) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef struct { s_t in; int n; } o_t;
  s_t x = '{1, 4};
  s_t y = '{3, 6};
  s_t q [$];
  bit c;
  s_t m [2];
  s_t k [2];
  s_t w [2][2];
  o_t o;
  initial begin
    q.push_back(x);
    q.push_back(y);
    c = 1;
    m = '{default: c ? y : x};
    w = '{default: c ? x : y};
    o = '{n: 0, default: c ? y : x};
    k = '{default: q[1]};
    $display("%0d %0d, %0d %0d", m[1].a, m[1].b, w[1][0].a, w[1][0].b);
    $display("%0d %0d, %0d %0d", o.in.a, o.in.b, k[1].a, k[1].b);
  end
endmodule
)",
               "3 6, 1 4\n3 6, 3 6\n");
}

TEST(WholeStructureDefaultSim, AnotherTypeGoesOnToTheMembers) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef struct packed { logic [3:0] h; logic [3:0] l; } p_t;
  function automatic p_t g(); return 8'h25; endfunction
  p_t q [2] = '{8'h11, 8'h12};
  s_t m [2];
  s_t n [2][2];
  s_t o [2];
  initial begin
    m = '{default: g()};
    n = '{default: g()};
    o = '{default: q[1]};
    $display("%0h %0h, %0h %0h", m[1].a, m[1].b, n[1][0].a, n[1][0].b);
    $display("%0h %0h", o[1].a, o[1].b);
  end
endmodule
)",
               "25 25, 25 25\n12 12\n");
}

}  // namespace
