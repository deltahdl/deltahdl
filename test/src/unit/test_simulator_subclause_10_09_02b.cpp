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

TEST(TypeKeyOfArrayMemberSim, CoversAQueueAndADynamicArray) {
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int n; } d_t;
  d_t m;
  initial begin
    m = '{int: 7};
    $display("%0d", m.n);
  end
endmodule
)",
               "7\n");
  ExpectOutput(R"(module t;
  typedef struct { int d []; int n; } d_t;
  d_t m;
  initial begin
    m = '{int: 7};
    $display("%0d", m.n);
  end
endmodule
)",
               "7\n");
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int d []; int n; } d_t;
  d_t m = '{int: 7};
  initial $display("%0d", m.n);
endmodule
)",
               "7\n");
  ExpectOutput(R"(module t;
  int q [$];
  initial q = '{int: 7};
endmodule
)",
               "");
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int n; } d_t;
  d_t m;
  initial begin
    m = '{int: 7, default: 0};
    $display("%0d", m.n);
  end
endmodule
)",
               "7\n");
}

TEST(TypeKeyOfArrayMemberSim, CoversThemInTheStructuresOfAnArray) {
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int n; } d_t;
  d_t m [2];
  initial begin
    m = '{int: 7};
    $display("%0d", m[1].n);
  end
endmodule
)",
               "7\n");
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int d []; int n; } d_t;
  d_t m [2] = '{int: 7};
  initial $display("%0d %0d", m[0].n, m[1].n);
endmodule
)",
               "7 7\n");
}

TEST(TypeKeyOfArrayMemberSim, CoversThemInsideAMember) {
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int d []; int n; } d_t;
  typedef struct { d_t in; int k; } o_t;
  o_t m;
  initial begin
    m = '{int: 7};
    $display("%0d %0d", m.in.n, m.k);
  end
endmodule
)",
               "7 7\n");
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int d []; int n; } d_t;
  typedef struct { d_t in; int k; } o_t;
  o_t m [2] = '{int: 7};
  initial $display("%0d %0d", m[1].in.n, m[1].k);
endmodule
)",
               "7 7\n");
}

TEST(TypeKeyOfArrayMemberSim, LeavesThemToBeUsedLikeAnyOther) {
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int d []; int n; } d_t;
  d_t m;
  initial begin
    m = '{int: 7};
    m.q.delete();
    m.q.push_back(3);
    m.d = new[2];
    m.d[1] = 5;
    $display("%0d %0d, %0d %0d, %0d", m.q.size(), m.q[0], m.d.size(), m.d[1],
        m.n);
  end
endmodule
)",
               "1 3, 2 5, 7\n");
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int d []; int n; } d_t;
  d_t m;
  initial begin
    m = '{int: 7, default: 0};
    m.q.delete();
    m.q.push_back(3);
    m.d = new[2];
    m.d[1] = 5;
    $display("%0d %0d, %0d %0d", m.q.size(), m.q[0], m.d.size(), m.d[1]);
  end
endmodule
)",
               "1 3, 2 5\n");
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int d []; int n; } d_t;
  d_t m;
  initial begin
    m = '{default: 7};
    m.q.delete();
    m.q.push_back(3);
    m.d = new[2];
    m.d[1] = 5;
    $display("%0d %0d, %0d %0d", m.q.size(), m.q[0], m.d.size(), m.d[1]);
  end
endmodule
)",
               "1 3, 2 5\n");
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int n; } d_t;
  d_t m;
  int wrong;
  initial begin
    m = '{int: 7, default: 0};
    foreach (m.q[i]) if (m.q[i] != 7) wrong++;
    $display("%0d %0d", wrong, m.n == 7);
  end
endmodule
)",
               "0 1\n");
}

TEST(TypeKeyOfArrayMemberSim, CoversAnAssociativeArray) {
  ExpectOutput(R"(module t;
  typedef struct { int a [string]; int n; } d_t;
  d_t m;
  initial begin
    m = '{int: 7};
    $display("%0d", m.n);
  end
endmodule
)",
               "7\n");
}

}  // namespace
