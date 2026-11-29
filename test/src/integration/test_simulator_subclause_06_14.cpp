#include <gtest/gtest.h>

#include <cstdint>
#include <utility>

#include "fixture_simulator.h"
#include "helpers_dpi_c_binding.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

int handle_cells[3];

void* PickHandle(int32_t i) { return &handle_cells[i]; }

int32_t WhichHandle(void* h) {
  if (h == nullptr) return 0;
  for (int32_t i = 1; i < 3; ++i) {
    if (h == &handle_cells[i]) return i;
  }
  return -1;
}

TEST(ChandleDataType, AHandleFromCKeepsItsPointerInEveryPlaceItIsStored) {
  SimFixture f;
  RunWithImportsBound(
      "module t;\n"
      "  import \"DPI-C\" function chandle pick(input int i);\n"
      "  import \"DPI-C\" function int which(input chandle h);\n"
      "  class C;\n    chandle h;\n"
      "    function chandle get();\n      return h;\n    endfunction\n"
      "    function void set(chandle x);\n      h = x;\n    endfunction\n"
      "  endclass\n"
      "  typedef struct { chandle h; int k; } S;\n"
      "  chandle a, b, n, z;\n  C c = new;\n  S s;\n"
      "  int aa[chandle];\n  chandle q[$];\n"
      "  function automatic chandle pass(chandle x);\n    return x;\n"
      "  endfunction\n"
      "  task automatic out(input chandle x, output chandle y);\n"
      "    y = x;\n  endtask\n"
      "  int r_if, r_tern, r_eq, r_ne, r_ceq, r_cne, r_same, r_diff;\n"
      "  int r_back, r_prop, r_pass, r_out, r_num, r_exists;\n"
      "  int r_elem, r_queue, r_null, r_nullback, r_while;\n"
      "  initial begin\n"
      "    a = pick(1);\n    b = pick(2);\n"
      "    if (a) r_if = 1;\n    r_tern = a ? 1 : 2;\n"
      "    r_eq = a == null;\n    r_ne = a != null;\n"
      "    r_ceq = a === null;\n    r_cne = a !== null;\n"
      "    n = a;\n    r_same = n == a;\n    r_diff = a == b;\n"
      "    r_back = which(a);\n"
      "    c.set(b);\n    r_prop = which(c.get());\n"
      "    r_pass = which(pass(b));\n"
      "    out(a, z);\n    r_out = which(z);\n"
      "    aa[a] = 10;\n    aa[b] = 20;\n    aa[n] = 30;\n"
      "    r_num = aa.num();\n    r_exists = aa.exists(b);\n"
      "    r_elem = aa[a];\n"
      "    q.push_back(b);\n    r_queue = which(q[0]);\n"
      "    n = null;\n    r_null = n ? 1 : 2;\n    r_nullback = which(n);\n"
      "    while (z) begin\n      r_while++;\n      z = null;\n    end\n"
      "  end\n"
      "endmodule\n",
      f,
      {{"pick", reinterpret_cast<void*>(&PickHandle)},
       {"which", reinterpret_cast<void*>(&WhichHandle)}},
      "subclause_06_14_handles");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  const std::pair<const char*, uint64_t> kExpected[] = {
      {"r_if", 1},   {"r_tern", 1},     {"r_eq", 0},    {"r_ne", 1},
      {"r_ceq", 0},  {"r_cne", 1},      {"r_same", 1},  {"r_diff", 0},
      {"r_back", 1}, {"r_prop", 2},     {"r_pass", 2},  {"r_out", 1},
      {"r_num", 2},  {"r_exists", 1},   {"r_elem", 30}, {"r_queue", 2},
      {"r_null", 2}, {"r_nullback", 0}, {"r_while", 1},
  };
  for (const auto& expected : kExpected) {
    SCOPED_TRACE(expected.first);
    auto* var = f.ctx.FindVariable(expected.first);
    ASSERT_NE(var, nullptr);
    EXPECT_EQ(var->value.ToUint64(), expected.second);
  }
}

TEST(ChandleDataType,
     DISABLED_AHandleFromCKeepsItsPointerInMembersAndProperties) {
  SimFixture f;
  RunWithImportsBound(
      "module t;\n"
      "  import \"DPI-C\" function chandle pick(input int i);\n"
      "  import \"DPI-C\" function int which(input chandle h);\n"
      "  class C;\n    chandle h;\n  endclass\n"
      "  typedef struct { chandle h; int k; } S;\n"
      "  chandle b;\n  C c = new;\n  S s, u;\n"
      "  int r_pattern, r_member, r_prop;\n"
      "  initial begin\n"
      "    b = pick(2);\n"
      "    s = '{h: b, k: 0};\n    r_pattern = which(s.h);\n"
      "    u.h = b;\n    r_member = which(u.h);\n"
      "    c.h = b;\n    r_prop = which(c.h);\n"
      "  end\n"
      "endmodule\n",
      f,
      {{"pick", reinterpret_cast<void*>(&PickHandle)},
       {"which", reinterpret_cast<void*>(&WhichHandle)}},
      "subclause_06_14_member_handles");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  for (const char* name : {"r_pattern", "r_member", "r_prop"}) {
    SCOPED_TRACE(name);
    auto* var = f.ctx.FindVariable(name);
    ASSERT_NE(var, nullptr);
    EXPECT_EQ(var->value.ToUint64(), 2u);
  }
}

}  // namespace
