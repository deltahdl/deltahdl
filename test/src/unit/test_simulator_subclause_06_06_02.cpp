#include <gtest/gtest.h>

#include "common/arena.h"
#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_designs_printing.h"
#include "simulator/net.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(UwireResolution, SingleDriverResolves) {
  Arena arena;
  auto* var = arena.Create<Variable>();
  var->value = MakeLogic4Vec(arena, 8);
  Net net;
  net.type = NetType::kUwire;
  net.resolved = var;
  net.drivers.push_back(MakeLogic4VecVal(arena, 8, 42));

  net.Resolve(arena);
  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(UwireResolution, UndrivenResolvesToZ) {
  Arena arena;
  auto* var = arena.Create<Variable>();
  var->value = MakeLogic4Vec(arena, 1);

  var->value.words[0].aval = 1;
  var->value.words[0].bval = 1;
  Net net;
  net.type = NetType::kUwire;
  net.resolved = var;

  net.Resolve(arena);
  EXPECT_EQ(var->value.words[0].aval & 1u, 1u);
  EXPECT_EQ(var->value.words[0].bval & 1u, 1u);
}

TEST(UwireDrivenThroughPorts, OneDriverOfEachBitIsAccepted) {
  ExpectEachPrints({
      {R"(module m(output wire o);
  assign o = 1;
endmodule
module t;
  uwire o;
  m u(.o(o));
  initial #1 $display("%b", o);
endmodule
)",
       "1\n"},
      {R"(module m(output wire o);
  assign o = 1;
endmodule
module t;
  uwire [1:0] o;
  m u(.o(o[0]));
  m v(.o(o[1]));
  initial #1 $display("%b", o);
endmodule
)",
       "11\n"},
      {R"(module m(output wire o);
  assign o = 1;
endmodule
module t;
  uwire [1:0] o;
  m u[2](.o(o));
  initial #1 $display("%b", o);
endmodule
)",
       "11\n"},
      {R"(module m(inout wire o);
endmodule
module t;
  uwire o;
  assign o = 0;
  m u(.o(o));
  initial #1 $display("%b", o);
endmodule
)",
       "0\n"},
  });
}

TEST(UwireOfAnotherScope, OneDriverOfEachBitIsAccepted) {
  ExpectEachPrints({
      {R"(module m(output wire o);
  assign o = 1;
endmodule
interface bus;
  uwire [3:0] o;
  uwire p;
  assign o[3] = 0;
endinterface
module t;
  bus b();
  m u(.o(b.o[2]));
  m v(.o(b.p));
  assign b.o[1:0] = 2'b10;
  initial #1 $display("%b %b", b.o, b.p);
endmodule
)",
       "0110 1\n"},
      {R"(module m(inout wire o);
endmodule
interface bus;
  uwire o;
endinterface
module t;
  bus b();
  m u(.o(b.o));
  m v(.o(b.o));
  assign b.o = 1;
  initial #1 $display("%b", b.o);
endmodule
)",
       "1\n"},
  });
}

TEST(UwireBehindAPort, ItsBitsHaveADriverEach) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module m(output uwire [2:0] o);
  assign o[0] = 1;
  assign o[2] = 0;
endmodule
module t;
  uwire [2:0] p;
  m u(p);
  initial #1 $display("%b", p);
endmodule
)",
                       f),
            "0z1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(UwireBehindAPort, AVariableOutputDrivesOneOfAnotherInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module m(output logic o);
  initial o = 1;
endmodule
module b;
  uwire o;
endmodule
module t;
  b u();
  m v(.o(u.o));
  initial #1 $display("%b", u.o);
endmodule
)",
                       f),
            "1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(OneBitOfAUwireByTwoNames, ASelectOutsideTheRangeDrivesNone) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  typedef struct packed { logic [1:0] a; logic b; } two;
  uwire two w;
  assign w.a[5] = 1;
  assign w[7] = 1;
  assign w.a = 2;
  assign w.b = 1;
  initial #1 $display("%b", w);
endmodule
)",
                       f),
            "101\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(OneBitOfAUwireByTwoNames, TheModuleAroundDrivesAnotherBit) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module low(output uwire [1:0] w);
  assign w[0] = 1;
endmodule
module t;
  wire [1:0] p;
  low m(p);
  assign m.w[1] = 0;
  initial #1 $display("%b", m.w);
endmodule
)",
                       f),
            "01\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(UwireDrivenInPart, AnInstanceAndTheModuleAroundItDriveABitEach) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module leaf(output wire q);
  assign q = 1;
endmodule
module low;
  uwire [1:0] w;
  leaf u(w[0]);
endmodule
module t;
  low m();
  assign m.w[1] = 0;
  initial #1 $display("%b", m.w);
endmodule
)",
                       f),
            "01\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
