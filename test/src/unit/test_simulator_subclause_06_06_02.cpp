#include <gtest/gtest.h>

#include "common/arena.h"
#include "common/types.h"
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

}  // namespace
