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

TEST(PackageTypeOfOwnNamesSim,
     AVectorAnEnumerationAndAStructureKeepThePackagesParts) {
  ExpectOutput(R"(package pk;
  typedef logic [3:0] n; typedef struct packed { n a; n b; } t;
endpackage
module top;
  typedef logic [1:0] n; typedef logic [1:0] u; typedef logic e;
  typedef logic r; typedef pk::t w; w v;
  initial begin v = '1; $display("%0d %0d", v, $bits(w)); end
endmodule
)",
               "255 8\n");
  ExpectOutput(R"(package pk;
  typedef enum logic [2:0] { A = 1, B = 6 } e; typedef e t;
endpackage
module top;
  typedef logic [1:0] n; typedef logic [1:0] u; typedef logic e;
  typedef logic r; typedef pk::t w; w v;
  initial begin v = v.last(); $display("%s %0d", v.name(), v); end
endmodule
)",
               "B 6\n");
  ExpectOutput(R"(package pk;
  typedef struct { logic [3:0] a; logic [7:0] b; } r; typedef r t;
endpackage
module top;
  typedef logic [1:0] n; typedef logic [1:0] u; typedef logic e;
  typedef logic r; typedef pk::t w; w v;
  initial begin v.a = 5; v.b = 200; $display("%0d %0d", v.a, v.b); end
endmodule
)",
               "5 200\n");
  ExpectOutput(R"(package pk;
  typedef logic [2:0] n; typedef enum n { A = 1, B = 6 } t;
endpackage
module top;
  typedef logic [1:0] n; typedef logic [1:0] u; typedef logic e;
  typedef logic r; typedef pk::t w; w v;
  initial begin v = v.last(); $display("%s %0d %0d", v.name(), v, $bits(w)); end
endmodule
)",
               "B 6 3\n");
  ExpectOutput(R"(package pk;
  typedef logic [6:0] u; typedef u x; typedef x t;
endpackage
module top;
  typedef logic [1:0] n; typedef logic [1:0] u; typedef logic e;
  typedef logic r; typedef pk::t w; w v;
  initial begin
    v = '1;
    $display("%0d %0d %0d %0d", v, $bits(w), $typename(v) == $typename(w),
        $typename(w) == $typename(u));
  end
endmodule
)",
               "127 7 1 0\n");
  ExpectOutput(R"(package pk;
  typedef logic [3:0] n; typedef n [1:0] t;
endpackage
module top;
  typedef logic [1:0] n; typedef logic [1:0] u; typedef logic e;
  typedef logic r; typedef pk::t w; w v;
  initial begin v = '1; $display("%0d %0d", v, $bits(w)); end
endmodule
)",
               "255 8\n");
}

TEST(PackageTypeOfOwnNamesSim,
     AModulesTypedefTakesThePackagesPartUnderALikeName) {
  ExpectOutput(R"(package pk;
  typedef logic [3:0] n; typedef logic [6:0] u;
  typedef enum logic [2:0] { A = 1, B = 6 } e;
  typedef struct { logic [3:0] a; logic [7:0] b; } r; typedef int d [2];
endpackage
module top;
  typedef logic [1:0] n; typedef logic [1:0] u; typedef logic e;
  typedef logic r; typedef logic d; typedef pk::n w [3]; w v;
  initial begin v[1] = '1; $display("%0d %0d", v[1], $bits(w)); end
endmodule
)",
               "15 12\n");
  ExpectOutput(R"(package pk;
  typedef logic [3:0] n; typedef logic [6:0] u;
  typedef enum logic [2:0] { A = 1, B = 6 } e;
  typedef struct { logic [3:0] a; logic [7:0] b; } r; typedef int d [2];
endpackage
module top;
  typedef logic [1:0] n; typedef logic [1:0] u; typedef logic e;
  typedef logic r; typedef logic d; typedef pk::e w; w v;
  initial begin v = v.last(); $display("%s %0d", v.name(), v); end
endmodule
)",
               "B 6\n");
  ExpectOutput(R"(package pk;
  typedef logic [3:0] n; typedef logic [6:0] u;
  typedef enum logic [2:0] { A = 1, B = 6 } e;
  typedef struct { logic [3:0] a; logic [7:0] b; } r; typedef int d [2];
endpackage
module top;
  typedef logic [1:0] n; typedef logic [1:0] u; typedef logic e;
  typedef logic r; typedef logic d; typedef pk::r w; w v;
  initial begin v.a = 5; v.b = 200; $display("%0d %0d", v.a, v.b); end
endmodule
)",
               "5 200\n");
  ExpectOutput(R"(package pk;
  typedef logic [3:0] n; typedef logic [6:0] u;
  typedef enum logic [2:0] { A = 1, B = 6 } e;
  typedef struct { logic [3:0] a; logic [7:0] b; } r; typedef int d [2];
endpackage
module top;
  typedef logic [1:0] n; typedef logic [1:0] u; typedef logic e;
  typedef logic r; typedef logic d; typedef pk::n w [$]; w v;
  initial begin v.push_back('1); $display("%0d %0d", v[0], v.size()); end
endmodule
)",
               "15 1\n");
  ExpectOutput(R"(package pk;
  typedef logic [3:0] n; typedef logic [6:0] u;
  typedef enum logic [2:0] { A = 1, B = 6 } e;
  typedef struct { logic [3:0] a; logic [7:0] b; } r; typedef int d [2];
endpackage
module top;
  typedef logic [1:0] n; typedef logic [1:0] u; typedef logic e;
  typedef logic r; typedef logic d; typedef int w [pk::n]; w v;
  initial begin
    v[20] = 3; v[8] = 5; $display("%0d %0d", v.exists(4), v.num());
  end
endmodule
)",
               "1 2\n");
  ExpectOutput(R"(package pk;
  typedef logic [3:0] n; typedef logic [6:0] u;
  typedef enum logic [2:0] { A = 1, B = 6 } e;
  typedef struct { logic [3:0] a; logic [7:0] b; } r; typedef int d [2];
endpackage
module top;
  typedef logic [1:0] n; typedef logic [1:0] u; typedef logic e;
  typedef logic r; typedef logic d;
  typedef struct packed { pk::n a; pk::n b; } w; w v;
  initial begin v = '1; $display("%0d %0d", v, $bits(w)); end
endmodule
)",
               "255 8\n");
  ExpectOutput(R"(package pk;
  typedef logic [3:0] n; typedef logic [6:0] u;
  typedef enum logic [2:0] { A = 1, B = 6 } e;
  typedef struct { logic [3:0] a; logic [7:0] b; } r; typedef int d [2];
endpackage
module top;
  typedef logic [1:0] n; typedef logic [1:0] u; typedef logic e;
  typedef logic r; typedef logic d; typedef struct { pk::r x; } w; w v;
  initial begin v.x.b = 200; $display("%0d", v.x.b); end
endmodule
)",
               "200\n");
  ExpectOutput(R"(package pk;
  typedef logic [3:0] n; typedef logic [6:0] u;
  typedef enum logic [2:0] { A = 1, B = 6 } e;
  typedef struct { logic [3:0] a; logic [7:0] b; } r; typedef int d [2];
endpackage
module top;
  typedef logic [1:0] n; typedef logic [1:0] u; typedef logic e;
  typedef logic r; typedef logic d; typedef struct { pk::d x; } w; w v;
  initial begin v.x[1] = 7; $display("%0d", v.x[1]); end
endmodule
)",
               "7\n");
}

TEST(PackageTypeOfOwnNamesSim, ACastToARenamedEnumerationGivesItsConstant) {
  ExpectOutput(R"(package pk;
  typedef enum {Y, N} c;
endpackage
module top;
  typedef pk::c yn; yn v;
  initial begin v = yn'(1); $display("%s %s", v.name(), v.last().name()); end
endmodule
)",
               "N N\n");
}

TEST(PackageTypeOfOwnNamesSim,
     DISABLED_AnArrayKeepsItsDimensionsUnderAnotherName) {
  ExpectOutput(R"(package pk;
  typedef logic [3:0] n; typedef n t [3];
endpackage
module top;
  typedef logic [1:0] n; typedef logic [1:0] u; typedef logic e;
  typedef logic r; typedef pk::t w; w v;
  initial begin v[1] = '1; $display("%0d %0d", v[1], $bits(w)); end
endmodule
)",
               "15 12\n");
  ExpectOutput(R"(package pk;
  typedef logic [3:0] n; typedef n t [3];
endpackage
module top;
  typedef pk::t w; w v;
  initial begin v[1] = '1; $display("%0d %0d", v[1], $bits(w)); end
endmodule
)",
               "15 12\n");
  ExpectOutput(R"(package pk;
  typedef logic [3:0] n; typedef n t [$];
endpackage
module top;
  typedef logic [1:0] n; typedef logic [1:0] u; typedef logic e;
  typedef logic r; typedef pk::t w; w v;
  initial begin v.push_back('1); $display("%0d %0d", v[0], v.size()); end
endmodule
)",
               "15 1\n");
  ExpectOutput(R"(package pk;
  typedef logic [3:0] n; typedef n t [$];
endpackage
module top;
  typedef pk::t w; w v;
  initial begin v.push_back('1); $display("%0d %0d", v[0], v.size()); end
endmodule
)",
               "15 1\n");
  ExpectOutput(R"(package pk;
  typedef logic [3:0] n; typedef int t [n];
endpackage
module top;
  typedef logic [1:0] n; typedef logic [1:0] u; typedef logic e;
  typedef logic r; typedef pk::t w; w v;
  initial begin
    v[20] = 3; v[8] = 5; $display("%0d %0d", v.exists(4), v.num());
  end
endmodule
)",
               "1 2\n");
  ExpectOutput(R"(package pk;
  typedef logic [3:0] n; typedef int t [n];
endpackage
module top;
  typedef pk::t w; w v;
  initial begin
    v[20] = 3; v[8] = 5; $display("%0d %0d", v.exists(4), v.num());
  end
endmodule
)",
               "1 2\n");
  ExpectOutput(R"(package pk;
  typedef logic [3:0] n; typedef logic [6:0] u;
  typedef enum logic [2:0] { A = 1, B = 6 } e;
  typedef struct { logic [3:0] a; logic [7:0] b; } r; typedef int d [2];
endpackage
module top;
  typedef logic [1:0] n; typedef logic [1:0] u; typedef logic e;
  typedef logic r; typedef logic d; typedef pk::d w [3]; w v;
  initial begin v[2][1] = 9; $display("%0d %0d", v[2][1], $bits(w)); end
endmodule
)",
               "9 192\n");
}

TEST(PackageTypeOfOwnNamesSim,
     DISABLED_AnEnumerationInAStructureHasItsMethods) {
  ExpectOutput(R"(package pk;
  typedef enum logic [2:0] { A = 1, B = 6 } e; typedef struct { e m; int k; } t;
endpackage
module top;
  typedef logic [1:0] n; typedef logic [1:0] u; typedef logic e;
  typedef logic r; typedef pk::t w; w v;
  string s; int found;
  initial begin
    v.m = v.m.last();
    s = $sformatf("%p", v);
    for (int i = 0; i < s.len(); i++) if (s[i] == "B") found++;
    $display("%s %0d %0d", v.m.name(), v.m, found);
  end
endmodule
)",
               "B 6 1\n");
  ExpectOutput(R"(package pk;
  typedef enum logic [2:0] { A = 1, B = 6 } e; typedef struct { e m; int k; } t;
endpackage
module top;
  typedef pk::t w; w v;
  string s; int found;
  initial begin
    v.m = v.m.last();
    s = $sformatf("%p", v);
    for (int i = 0; i < s.len(); i++) if (s[i] == "B") found++;
    $display("%s %0d %0d", v.m.name(), v.m, found);
  end
endmodule
)",
               "B 6 1\n");
  ExpectOutput(R"(package pk;
  typedef logic [3:0] n; typedef logic [6:0] u;
  typedef enum logic [2:0] { A = 1, B = 6 } e;
  typedef struct { logic [3:0] a; logic [7:0] b; } r; typedef int d [2];
endpackage
module top;
  typedef logic [1:0] n; typedef logic [1:0] u; typedef logic e;
  typedef logic r; typedef logic d; typedef struct { pk::e m; int k; } w; w v;
  string s; int found;
  initial begin
    v.m = v.m.last();
    s = $sformatf("%p", v);
    for (int i = 0; i < s.len(); i++) if (s[i] == "B") found++;
    $display("%s %0d %0d", v.m.name(), v.m, found);
  end
endmodule
)",
               "B 6 1\n");
  ExpectOutput(R"(module top;
  typedef enum logic [2:0] { A = 1, B = 6 } e; typedef struct { e m; int k; } w;
  w v;
  string s; int found;
  initial begin
    v.m = v.m.last();
    s = $sformatf("%p", v);
    for (int i = 0; i < s.len(); i++) if (s[i] == "B") found++;
    $display("%s %0d %0d", v.m.name(), v.m, found);
  end
endmodule
)",
               "B 6 1\n");
  ExpectOutput(R"(package pk;
  typedef enum logic [2:0] { A = 1, B = 6 } e;
endpackage
module top;
  typedef struct { pk::e m; int k; } w; w v;
  string s; int found;
  initial begin
    v.m = v.m.last();
    s = $sformatf("%p", v);
    for (int i = 0; i < s.len(); i++) if (s[i] == "B") found++;
    $display("%s %0d %0d", v.m.name(), v.m, found);
  end
endmodule
)",
               "B 6 1\n");
  ExpectOutput(R"(package pk;
  typedef enum logic [2:0] { A = 1, B = 6 } e; typedef struct { e m; int k; } t;
endpackage
module top;
  pk::t v;
  string s; int found;
  initial begin
    v.m = v.m.last();
    s = $sformatf("%p", v);
    for (int i = 0; i < s.len(); i++) if (s[i] == "B") found++;
    $display("%s %0d %0d", v.m.name(), v.m, found);
  end
endmodule
)",
               "B 6 1\n");
  ExpectOutput(R"(package pk;
  typedef enum logic [2:0] { A = 1, B = 6 } e; typedef struct { e m; int k; } t;
endpackage
module top;
  import pk::*;
  t v;
  string s; int found;
  initial begin
    v.m = v.m.last();
    s = $sformatf("%p", v);
    for (int i = 0; i < s.len(); i++) if (s[i] == "B") found++;
    $display("%s %0d %0d", v.m.name(), v.m, found);
  end
endmodule
)",
               "B 6 1\n");
  ExpectOutput(R"(package pk;
  typedef enum logic [2:0] { A = 1, B = 6 } e; typedef struct { e m; int k; } t;
endpackage
module top;
  pk::t v;
  string s; int found;
  initial begin
    v.m = pk::B;
    s = $sformatf("%p", v);
    for (int i = 0; i < s.len(); i++) if (s[i] == "B") found++;
    $display("%s %0d %0d", v.m.name(), v.m, found);
  end
endmodule
)",
               "B 6 1\n");
}

}  // namespace
