#include <gtest/gtest.h>

#include <span>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

struct Design {
  std::string_view source;
  std::string_view output;
};

void ExpectOutputs(std::span<const Design> designs) {
  for (const Design& design : designs) {
    SCOPED_TRACE(design.source);
    SimFixture f;
    EXPECT_EQ(RunCapture(std::string(design.source), f), design.output);
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(TypeTakenThroughAPortSim, AStringAndARealWrittenInPlaceStayWhatTheyAre) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef string t; endinterface
module sub(i p);
  typedef p.t t; t v;
  initial begin v = "abc"; $display("%s %0d", v, v.len()); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "abc 3\n"},
      {R"(interface i; typedef real t; endinterface
module sub(i p);
  typedef p.t t; t v;
  initial begin v = 1.5; $display("%g", v); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "1.5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim, AMemberWrittenInPlaceKeepsItsType) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef struct { struct { logic [3:0] a; logic [7:0] b; }
    x; int k; } t; endinterface
module sub(i p);
  typedef p.t t; t v;
  initial begin v.x.b = 200; v.x.a = 5; $display("%0d %0d", v.x.a, v.x.b); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "5 200\n"},
      {R"(interface i; typedef struct { logic [3:0] a [2]; } t; endinterface
module sub(i p);
  typedef p.t t; t v;
  initial begin v.a[1] = 9; $display("%0d", v.a[1]); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "9\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim, TwoInstancesOfOneInterfaceGiveOneType) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef logic [4:0] t; endinterface
module sub(i p);
  typedef p.t t; t v;
  initial begin v = '1; $display("%0d %0d", v, $bits(t)); end
endmodule
module top; i a(); i b(); sub s(a); sub u(b); endmodule
)",
       "31 5\n31 5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim, ItsNameIsThatOfTheTypeItStandsFor) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef logic [6:0] u; typedef u t;
    typedef logic [5:0] o; endinterface
module sub(i p);
  typedef p.t t; typedef p.u r; typedef p.o o; t v;
  initial $display("%0d %0d %0d", $typename(t) == $typename(r),
    $typename(v) == $typename(t), $typename(t) == $typename(o));
endmodule
module top; i n(); sub s(n); endmodule
)",
       "1 1 0\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim,
     AVariableOfTheInterfaceTakesItsValueThroughThePort) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef logic [6:0] u; typedef u t; t w; endinterface
module sub(i p);
  initial begin p.w = '1; $display("%0d", p.w); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "127\n"},
      {R"(interface i; typedef enum { Y, N } r; typedef r t; r w; endinterface
module sub(i p); typedef p.t t; t v; assign p.w = v; initial begin v = v.last();
    #1 $display("%s %s", v.name(), p.w.name()); end endmodule
module top; i n(); sub s(n); endmodule
)",
       "N N\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim, DISABLED_TheConnectedInstancesParameterSizesIt) {
  constexpr Design kDesigns[] = {
      {R"(interface i #(int W = 1); typedef logic [W-1:0] t; endinterface
module sub #(int D = 0) (interface p);
  typedef p.t t; t v;
  initial begin v = '1; #D $display("%0d %0d", v, $bits(t)); end
endmodule
module top; i #(3) a(); i #(6) b(); sub #(1) s(.p(a)); sub #(2) u(.p(b));
    endmodule
)",
       "7 3\n63 6\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim,
     DISABLED_TypesOfOneNameInTwoInterfacesKeepTheirSizes) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef logic [4:0] t; endinterface
interface j; typedef logic [8:0] t; endinterface
module sub #(int D = 0) (interface p);
  typedef p.t t; t v;
  initial begin v = '1; #D $display("%0d %0d", v, $bits(t)); end
endmodule
module top; i a(); j b(); sub #(1) s(.p(a)); sub #(2) u(.p(b)); endmodule
)",
       "31 5\n511 9\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim,
     DISABLED_AnEnumerationInAStructureHasItsMethods) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef struct { enum logic [2:0] { A = 1, B = 6 } m;
    int k; } t; endinterface
module sub(i p);
  typedef p.t t; t v;
  string s; int found;
  initial begin
    v.m = v.m.last();
    s = $sformatf("%p", v);
    for (int n = 0; n < s.len(); n++) if (s[n] == "B") found++;
    $display("%s %0d %0d", v.m.name(), v.m, found);
  end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "B 6 1\n"},
      {R"(interface i; int q; endinterface
module sub(i p);
  typedef struct { enum logic [2:0] { A = 1, B = 6 } m; int k; } t; t v;
  string s; int found;
  initial begin
    v.m = v.m.last();
    s = $sformatf("%p", v);
    for (int n = 0; n < s.len(); n++) if (s[n] == "B") found++;
    $display("%s %0d %0d", v.m.name(), v.m, found);
  end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "B 6 1\n"},
      {R"(interface i; int q; endinterface
module sub(i p);
  typedef enum logic [2:0] { A = 1, B = 6 } e; typedef struct { e m; int k; } t;
    t v;
  string s; int found;
  initial begin
    v.m = v.m.last();
    s = $sformatf("%p", v);
    for (int n = 0; n < s.len(); n++) if (s[n] == "B") found++;
    $display("%s %0d %0d", v.m.name(), v.m, found);
  end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "B 6 1\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim,
     DISABLED_AnEnumerationInAStructureBehindThePortHasItsMethods) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef enum logic [2:0] { A = 1, B = 6 } e;
    typedef struct { e m; int k; } t; t w; typedef e x; x y; endinterface
module sub(i p);
  initial begin p.w.m = p.w.m.last(); $display("%s %0d", p.w.m.name(), p.w.m);
    p.y = p.y.last(); $display("%s", p.y.name()); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "B 6\nB\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim, DISABLED_AStructureIsCopiedOutOfTheInterface) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef struct { int a; string s; } t; t w; endinterface
module sub(i p); typedef p.t t; t v; initial begin p.w.a = 5; v = p.w;
    $display("%0d", v.a); end endmodule
module top; i n(); sub s(n); endmodule
)",
       "5\n"},
      {R"(interface i; typedef struct { int a; string s; } r; typedef r t; r w;
    endinterface
module sub(i p); typedef p.t t; t v; initial begin p.w.a = 5; v = p.w;
    $display("%0d", v.a); end endmodule
module top; i n(); sub s(n); endmodule
)",
       "5\n"},
  };
  ExpectOutputs(kDesigns);
}

}  // namespace
