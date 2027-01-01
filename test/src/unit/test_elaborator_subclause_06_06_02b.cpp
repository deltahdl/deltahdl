#include <gtest/gtest.h>

#include "fixture_elaborator.h"
#include "helpers_designs_reported.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(UwireDrivenThroughPorts, ASecondDriverIsReported) {
  ExpectEachReported("6.6.2",
                     {
                         {R"(module m(output uwire o);
  assign o = 1;
endmodule
module t;
  uwire o;
  m u(.o(o));
  m v(.o(o));
  initial #1 $display("%b", o);
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 7},
                         {R"(module m(output wire o);
  assign o = 1;
endmodule
module t;
  uwire o;
  m u(.o(o));
  m v(.o(o));
  initial #1 $display("%b", o);
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 7},
                         {R"(module m(output uwire o);
  assign o = 1;
endmodule
module t;
  uwire o;
  assign o = 1;
  m u(.o(o));
  initial #1 $display("%b", o);
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 7},
                         {R"(module m(output wire o);
  assign o = 1;
endmodule
module t;
  uwire o;
  assign o = 1;
  m u(.o(o));
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 7},
                         {R"(module m(output wire o);
  assign o = 1;
endmodule
module t;
  uwire o;
  wire a;
  buf (o, a);
  m u(.o(o));
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 8},
                         {R"(module m(output wire o);
  assign o = 1;
endmodule
module t;
  uwire o;
  m u[2](.o(o));
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 6},
                         {R"(module m(output wire o);
  assign o = 1;
endmodule
module t;
  uwire [1:0] o;
  m u(.o(o[0]));
  m v(.o(o[0]));
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 7},
                         {R"(module m(output wire [1:0] o);
  assign o = 1;
endmodule
module t;
  uwire a;
  m u(.o({a, a}));
endmodule
)",
                          "uwire 'a' cannot have multiple drivers", 6},
                         {R"(module m(output wire o);
  assign o = 1;
endmodule
module t;
  uwire o;
  assign o = 1;
endmodule
bind t m u(.o(o));
)",
                          "uwire 'o' cannot have multiple drivers", 8},
                         {R"(module m(output wire o);
  assign o = 1;
endmodule
module t;
  uwire o;
endmodule
bind t m u(.o(o));
bind t m v(.o(o));
)",
                          "uwire 'o' cannot have multiple drivers", 8},
                         {R"(module m(output uwire o);
  assign o = 1;
endmodule
module t;
  uwire o;
  initial #1 $display("%b", o);
endmodule
bind t m u(.o(o));
bind t m v(.o(o));
)",
                          "uwire 'o' cannot have multiple drivers", 9},
                         {R"(module m(output wire o);
  assign o = 1;
endmodule
module t;
  if (1) begin : g
    uwire o;
    m u(.o(o));
    m v(.o(o));
  end
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 8},
                         {R"(interface bus(output wire o);
  assign o = 1;
endinterface
module t;
  uwire o;
  bus a(.o(o));
  bus b(.o(o));
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 7},
                         {R"(module m(output wire [3:0] o);
  assign o[2:0] = 1;
endmodule
module n(output wire [3:0] o);
  assign o[3:2] = 1;
endmodule
module t;
  uwire [3:0] o;
  m u(.o(o));
  n v(.o(o));
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 10},
                         {R"(module m(output .w(s.hi));
  wire struct packed {logic [1:0] hi; logic [1:0] lo;} s;
  assign s = 4'b0110;
endmodule
module t;
  typedef struct packed {logic [1:0] a; logic [1:0] b;} two;
  uwire two o;
  uwire [1:0] p;
  m u(.w(o.a));
  m v(.w(o[3:2]));
  m x(.w(o.b));
  m y(.w(p));
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 10},
                         {R"(module m(output wire [1:0] o);
  assign o = 1;
endmodule
module t;
  uwire [5:0] o;
  wire a;
  m u[2](.o(o[3:0]));
  assign o[3] = a;
  assign o[5:4] = 0;
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 8},
                     });
}

TEST(UwireMergedThroughAPort, DriversOfBothSidesMeet) {
  ExpectEachReported("6.6.2",
                     {
                         {R"(module m(output uwire o);
  assign o = 1;
endmodule
module t;
  wire o;
  assign o = 0;
  m u(.o(o));
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 7},
                         {R"(module m(inout uwire o);
  assign o = 1;
endmodule
module t;
  wire o;
  assign o = 0;
  m u(.o(o));
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 7},
                         {R"(module m(output uwire o);
  assign o = 1;
endmodule
module n(output wire o);
  assign o = 0;
endmodule
module t;
  wire o;
  m u(.o(o));
  n v(.o(o));
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 10},
                         {R"(module m(inout uwire o);
  assign o = 1;
endmodule
module t;
  uwire o;
  assign o = 0;
  m u(.o(o));
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 7},
                         {R"(module m(inout wire o);
  assign o = 1;
endmodule
module t;
  uwire o;
  m u(.o(o));
  m v(.o(o));
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 7},
                         {R"(module m(input wire o);
  assign o = 1;
endmodule
module t;
  uwire o;
  assign o = 0;
  m u(.o(o));
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 7},
                         {R"(module l(output wire o);
  assign o = 1;
endmodule
module m(output wire o);
  l a(.o(o));
  l b(.o(o));
endmodule
module t;
  uwire o;
  m u(.o(o));
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 10},
                         {R"(module m(inout uwire o);
endmodule
module t;
  wire o;
  assign o = 1;
  assign o = 0;
  m u(.o(o));
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 7},
                         {R"(module m(inout uwire o);
endmodule
module t;
  wire o;
  m u(.o(o));
  assign o = 1;
  assign o = 0;
endmodule
)",
                          "uwire 'o' cannot have multiple drivers", 7},
                     });
}

TEST(UwireMergedThroughAPort, OneDriverOfEachBitIsAccepted) {
  for (const char* design : {R"(module m(output wire o);
endmodule
module t;
  uwire o;
  assign o = 0;
  m u(.o(o));
endmodule
)",
                             R"(module m(output wire [3:0] o);
  assign o[2:0] = 1;
endmodule
module n(output wire [3:0] o);
  assign o[3] = 1;
endmodule
module t;
  uwire [3:0] o;
  m u(.o(o));
  n v(.o(o));
endmodule
)"}) {
    SCOPED_TRACE(design);
    ElabFixture f;
    ElaborateSrc(design, f);
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(UwireDrivenThroughPorts, DriversThatMeetInsideAreReportedThereAlone) {
  ElabFixture f;
  ElaborateSrc(R"(module m(output uwire o);
  assign o = 1;
  assign o = 0;
endmodule
module t;
  wire o;
  m u(.o(o));
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "uwire 'o' cannot have multiple drivers", 3,
                            "6.6.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
