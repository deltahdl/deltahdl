#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

uint8_t Bit0(const Variable& v) {
  uint64_t a = v.value.words[0].aval & 1U;
  uint64_t b = v.value.words[0].bval & 1U;
  return static_cast<uint8_t>((b << 1U) | a);
}

constexpr uint8_t kVal1 = 1;
constexpr uint8_t kValZ = 2;
constexpr uint8_t kValX = 3;

TEST(NetDefaultValue, UndrivenWireDefaultsToZ) {
  LowerFixture f;
  auto* var = RunAndFindVar("module t; wire w; endmodule\n", f, "w");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(Bit0(*var), kValZ);
}

TEST(NetDefaultValue, UndrivenTriDefaultsToZ) {
  LowerFixture f;
  auto* var = RunAndFindVar("module t; tri w; endmodule\n", f, "w");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(Bit0(*var), kValZ);
}

TEST(NetDefaultValue, DrivenNetAssumesDriverValue) {
  LowerFixture f;
  auto* var =
      RunAndFindVar("module t; wire w; assign w = 1'b1; endmodule\n", f, "w");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(Bit0(*var), kVal1);
}

TEST(NetDefaultValue, UndrivenVectorWireAllBitsZ) {
  LowerFixture f;
  auto* var = RunAndFindVar("module t; wire [3:0] w; endmodule\n", f, "w");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.words[0].aval & 0xFU, 0x0u);
  EXPECT_EQ(var->value.words[0].bval & 0xFU, 0xFu);
}

TEST(NetDefaultValue, UndrivenTriregDefaultsToX) {
  LowerFixture f;
  auto* var = RunAndFindVar("module t; trireg r; endmodule\n", f, "r");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(Bit0(*var), kValX);
}

TEST(NetDefaultValue, UndrivenVectorTriregAllBitsX) {
  LowerFixture f;
  auto* var = RunAndFindVar("module t; trireg [3:0] r; endmodule\n", f, "r");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.words[0].aval & 0xFU, 0xFu);
  EXPECT_EQ(var->value.words[0].bval & 0xFU, 0xFu);
}

TEST(NetDefaultValue, NetTypeKeywordBeforeADataTypeDecidesResolution) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  tri0 logic n0;\n"
                       "  tri1 logic [3:0] n1;\n"
                       "  wand logic w;\n"
                       "  assign w = 1'b1;\n"
                       "  assign w = 1'b0;\n"
                       "  initial #1 $display(\"%b %b %b\", n0, n1, w);\n"
                       "endmodule\n",
                       f),
            "0 1111 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StructNetLayout, TypedefStructWireReadsItsMembers) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  typedef struct packed { logic [7:0] opcode; logic [23:0] imm; } "
      "instruction_t;\n"
      "  instruction_t instr;\n"
      "  wire instruction_t w;\n"
      "  assign w = instr;\n"
      "  int o, hi, im, nbits;\n"
      "  initial begin\n"
      "    instr.opcode = 8'hA5;\n"
      "    instr.imm = 24'h123456;\n"
      "    #1;\n"
      "    o = w.opcode;\n"
      "    hi = w[31:24];\n"
      "    im = w.imm;\n"
      "    nbits = $bits(w);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* o = f.ctx.FindVariable("o");
  auto* hi = f.ctx.FindVariable("hi");
  auto* im = f.ctx.FindVariable("im");
  auto* nbits = f.ctx.FindVariable("nbits");
  ASSERT_NE(o, nullptr);
  ASSERT_NE(hi, nullptr);
  ASSERT_NE(im, nullptr);
  ASSERT_NE(nbits, nullptr);
  EXPECT_EQ(o->value.ToUint64(), 165u);
  EXPECT_EQ(hi->value.ToUint64(), 165u);
  EXPECT_EQ(im->value.ToUint64(), 0x123456u);
  EXPECT_EQ(nbits->value.ToUint64(), 32u);
}

TEST(StructNetLayout, ChildInstanceStructWireReadsItsMembers) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package A;\n"
      "  typedef struct packed { logic [7:0] opcode; logic [23:0] imm; } "
      "instruction_t;\n"
      "endpackage\n"
      "module M(input logic [31:0] bus);\n"
      "  import A::*;\n"
      "  wire instruction_t w;\n"
      "  assign w = bus;\n"
      "  int op, top8, low24;\n"
      "  initial #1 begin\n"
      "    op = w.opcode;\n"
      "    top8 = w[31:24];\n"
      "    low24 = w.imm;\n"
      "  end\n"
      "endmodule\n"
      "module top;\n"
      "  logic [31:0] word = 32'h3CABCDEF;\n"
      "  M m(.bus(word));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* op = f.ctx.FindVariable("m.op");
  auto* top8 = f.ctx.FindVariable("m.top8");
  auto* low24 = f.ctx.FindVariable("m.low24");
  ASSERT_NE(op, nullptr);
  ASSERT_NE(top8, nullptr);
  ASSERT_NE(low24, nullptr);
  EXPECT_EQ(op->value.ToUint64(), 60u);
  EXPECT_EQ(top8->value.ToUint64(), 60u);
  EXPECT_EQ(low24->value.ToUint64(), 0xABCDEFu);
}

TEST(StructNetLayout, AnonymousPackedStructWireReadsItsMembers) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  wire struct packed { logic ecc; logic [7:0] data; } memsig;\n"
      "  assign memsig = {1'b1, 8'h5A};\n"
      "  int e, d;\n"
      "  initial #1 begin\n"
      "    e = memsig.ecc;\n"
      "    d = memsig.data;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* e = f.ctx.FindVariable("e");
  auto* d = f.ctx.FindVariable("d");
  ASSERT_NE(e, nullptr);
  ASSERT_NE(d, nullptr);
  EXPECT_EQ(e->value.ToUint64(), 1u);
  EXPECT_EQ(d->value.ToUint64(), 90u);
}

TEST(NetDefaultValue, NetsOfFourStateTypesTakeTheirWidthsAndStartAtZOrTriregX) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  trireg (large) logic #(0, 0, 0) cap1;\n"
      "  typedef logic [31:0] addressT;\n"
      "  wire addressT w1;\n"
      "  wire struct packed { logic ecc; logic [7:0] data; } memsig;\n"
      "  initial #1 $display(\"%b %v %0d %0d %b %b\", cap1, cap1, $bits(w1),\n"
      "                      $bits(memsig), w1[31:28], memsig);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "x LaX 32 9 zzzz zzzzzzzzz\n");
}

std::string ArrayPortRun(std::string_view port, std::string_view inside,
                         std::string_view outside) {
  const std::string kRest = "  " + std::string(inside) +
                            "\nendmodule\nmodule t;\n  " +
                            std::string(outside) + "\nendmodule\n";
  const std::string kType = "typedef logic [3:0] v4;\n";
  SimFixture listed;
  std::string out = RunCapture(
      kType + "module d(" + std::string(port) + ");\n" + kRest, listed);
  EXPECT_FALSE(listed.diag.HasErrors());
  SimFixture in_body;
  EXPECT_EQ(
      RunCapture(kType + "module d(p);\n  " + std::string(port) + ";\n" + kRest,
                 in_body),
      out);
  EXPECT_FALSE(in_body.diag.HasErrors());
  return out;
}

TEST(NetArrayPort, AnInputsElementsKeepTheirXAndZBits) {
  for (std::string_view net :
       {"wire [3:0]", "tri [3:0]", "wand [3:0]", "wor [3:0]", "wire v4"}) {
    EXPECT_EQ(
        ArrayPortRun("input " + std::string(net) + " p [2]",
                     "initial #1 $display(\"%b %b\", p[0], p[1]);",
                     "logic [3:0] y [2]; initial y[0] = 4'b1x0z; d u(y);"),
        "1x0z xxxx\n")
        << net;
  }
}

TEST(NetArrayPort, AnOutputsElementWithNoDriverIsHighImpedance) {
  for (std::string_view net :
       {"wire [3:0]", "tri [3:0]", "wand [3:0]", "wor [3:0]",
        "wire logic [3:0]", "wire v4", "[3:0]"}) {
    EXPECT_EQ(ArrayPortRun("output " + std::string(net) + " p [2]",
                           "assign p[1] = 4'b1x0z;",
                           "wire [3:0] y [2]; d u(y);\n"
                           "  initial #1 $display(\"%b %b\", y[0], y[1]);"),
              "zzzz 1x0z\n")
        << net;
  }
}

TEST(NetArrayPort, AnElementWithNoDriverHasItsNetTypesValue) {
  struct Place {
    std::string_view net;
    std::string_view value;
  };
  for (const Place& place :
       {Place{"wire", "zzzz"}, Place{"tri0", "0000"}, Place{"tri1", "1111"},
        Place{"supply0", "0000"}, Place{"supply1", "1111"},
        Place{"trireg", "xxxx"}}) {
    EXPECT_EQ(
        ArrayPortRun("inout " + std::string(place.net) + " [3:0] p [2]",
                     "initial #1 $display(\"%b %b\", p[0], p[1]);", "d u();"),
        std::string(place.value) + " " + std::string(place.value) + "\n")
        << place.net;
  }
}

TEST(NetArrayPort, AVariablePortsElementsStayOfTheirType) {
  EXPECT_EQ(ArrayPortRun("output logic [3:0] p [2]", "initial p[1] = 4'b1x0z;",
                         "wire [3:0] y [2]; d u(y);\n"
                         "  initial #1 $display(\"%b %b\", y[0], y[1]);"),
            "xxxx 1x0z\n");
  EXPECT_EQ(ArrayPortRun("input var bit [3:0] p [2]",
                         "initial #1 $display(\"%b %b\", p[0], p[1]);",
                         "logic [3:0] y [2]; initial y[0] = 4'b1x0z; d u(y);"),
            "1000 0000\n");
}

TEST(MemberOfAStructuredNet,
     DISABLED_AnInoutPortDrivesOneOfAnUnpackedStructure) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct {logic [3:0] hi; logic [3:0] lo;} s_t;
module mid(inout wire [3:0] w);
  assign w = 4'h5;
endmodule
module t;
  wire s_t s;
  mid m(.w(s.lo));
  assign s.hi = 4'ha;
  initial #1 $display("%h%h", s.hi, s.lo);
endmodule
)",
                       f),
            "a5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MemberOfAStructuredNet, DISABLED_AnInoutPortIsJoinedToOneOfAnElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module mid(inout .w(u[1].a));
  wire struct packed { logic a, b; } u [2];
  assign u[1] = 2'b10;
endmodule
module t;
  wire p;
  mid m(.w(p));
  initial #1 $display("%b", p);
endmodule
)",
                       f),
            "1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
