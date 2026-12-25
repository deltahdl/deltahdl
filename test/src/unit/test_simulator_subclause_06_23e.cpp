#include <gtest/gtest.h>

#include <array>
#include <cstddef>
#include <cstdint>
#include <format>
#include <span>
#include <string>
#include <string_view>

#include "helpers_scheduler.h"

using namespace delta;

namespace {

struct Comparison {
  const char* text;
  bool holds;
};

constexpr const char* kOutsideTheModule =
    "package pk;\n"
    "  function automatic shortint pf(); return 0; endfunction\n"
    "  import \"DPI-C\" function longint pd();\n"
    "  class KC;\n"
    "    shortint kv;\n"
    "    static function longint ksf(); return 0; endfunction\n"
    "  endclass\n"
    "  class KD extends KC;\n"
    "  endclass\n"
    "endpackage\n"
    "function automatic byte uf(); return 0; endfunction\n"
    "import \"DPI-C\" function real ud();\n";

constexpr const char* kOperands =
    "  import pk::pf;\n"
    "  import \"DPI-C\" function shortreal md(input int n);\n"
    "  byte a;\n"
    "  bit [7:0] b;\n"
    "  logic [3:0] c;\n"
    "  shortint s;\n"
    "  logic [7:0] v;\n"
    "  logic signed [7:0] sv;\n"
    "  logic [3:0][7:0] pk;\n"
    "  int i;\n"
    "  logic [5:0] x;\n"
    "  real rl;\n"
    "  shortreal srl;\n"
    "  bit flag;\n"
    "  typedef struct packed { byte f; logic [2:0] g; } ps_t;\n"
    "  ps_t p;\n"
    "  bit [5:0] arr [4];\n"
    "  typedef enum {E0, E1} e_t;\n"
    "  localparam byte P = 3;\n"
    "  e_t en;\n"
    "  string str;\n"
    "  int dyn [];\n"
    "  int que [$];\n"
    "  byte bq [$];\n"
    "  int aa [string];\n"
    "  shortint ia [4];\n"
    "  int ai [byte];\n"
    "  int ab [bit [3:0]];\n"
    "  logic [3:0] u [2];\n"
    "  wire [3:0] un [2];\n"
    "  int m [2][3];\n"
    "  int am [byte][3];\n"
    "  int fq [2][$];\n"
    "  realtime rt;\n"
    "  typedef union packed {\n"
    "    bit [7:0] all;\n"
    "    bit [1:0][3:0] halves;\n"
    "  } pu_t;\n"
    "  pu_t pu;\n"
    "  ps_t [1:0] psa;\n"
    "  ps_t pse [4];\n"
    "  reg signed [1:0][3:0] rp;\n"
    "  e_t ea [4];\n"
    "  typedef logic [3:0] u_t [2];\n"
    "  typedef logic [3:0] ur_t [0:1];\n"
    "  typedef logic [3:0] ud_t [1:0];\n"
    "  typedef bit [3:0] ub_t [2];\n"
    "  typedef u_t ua_t;\n"
    "  typedef int i3_t [3];\n"
    "  typedef int i3r_t [1:3];\n"
    "  typedef i3_t i23_t [2];\n"
    "  typedef int dyn_t [];\n"
    "  typedef int iq_t [$];\n"
    "  typedef int aas_t [string];\n"
    "  typedef int aai_t [int];\n"
    "  typedef byte bq_t [$];\n"
    "  typedef bit [5:0] b6q_t [$];\n"
    "  typedef int i3q_t [$][3];\n"
    "  class C;\n"
    "    byte x;\n"
    "    logic [3:0] y [2];\n"
    "    function shortint f(); return 0; endfunction\n"
    "    function byte index(); return 0; endfunction\n"
    "    function shortint min(); return 0; endfunction\n"
    "    static function bit [2:0] sf(); return 0; endfunction\n"
    "    virtual function real vf(); return 0; endfunction\n"
    "  endclass\n"
    "  class D extends C;\n"
    "    int z;\n"
    "  endclass\n"
    "  class PC #(int W = 4, type T = byte);\n"
    "    logic [W-1:0] w;\n"
    "    T t;\n"
    "  endclass\n"
    "  typedef C c_t;\n"
    "  typedef PC #(8) pc8_t;\n"
    "  C h;\n"
    "  D dh;\n"
    "  pk::KC kh;\n"
    "  PC #(8) p8;\n"
    "  PC #(8, int) p8i;\n"
    "  PC pd;\n";

constexpr std::array kArithmetic = {
    Comparison{"type(pu + pu) == type(bit [7:0])", true},
    Comparison{"type(a + b) == type(bit [7:0])", true},
    Comparison{"type(a + b) == type(byte)", false},
    Comparison{"type(a + s) == type(shortint)", true},
    Comparison{"type(a + s) == type(bit [15:0])", false},
    Comparison{"type(a + c) == type(logic [7:0])", true},
    Comparison{"type(a + c) == type(bit [7:0])", false},
    Comparison{"type(-a) == type(byte)", true},
    Comparison{"type(-a) == type(bit [7:0])", false},
    Comparison{"type(a + b) == type(b + a)", true},
    Comparison{"type(a + b) != type(a + c)", true},
};

constexpr std::array kBitwiseAndShift = {
    Comparison{"type(c << b) == type(logic [3:0])", true},
    Comparison{"type(a & b) == type(bit [7:0])", true},
    Comparison{"type(a & c) == type(bit [7:0])", false},
    Comparison{"type(a << b) == type(byte)", true},
    Comparison{"type(a << b) == type(bit [7:0])", false},
    Comparison{"type(a >>> c) == type(logic signed [7:0])", true},
    Comparison{"type(a >>> c) == type(byte)", false},
};

constexpr std::array kOneBitResults = {
    Comparison{"type(c == a) == type(logic)", true},
    Comparison{"type(a < b) == type(bit)", true},
    Comparison{"type(a < b) == type(logic)", false},
    Comparison{"type(a == c) == type(logic)", true},
    Comparison{"type(a == c) == type(bit)", false},
    Comparison{"type(a && b) == type(bit)", true},
    Comparison{"type(a && b) == type(bit [7:0])", false},
    Comparison{"type(&b) == type(bit)", true},
    Comparison{"type(!c) == type(logic)", true},
    Comparison{"type(b inside {a, b}) == type(bit)", true},
    Comparison{"type(c inside {a}) == type(bit)", false},
    Comparison{"type(b inside {[a:s]}) == type(bit)", true},
    Comparison{"type(b inside {[c:a]}) == type(logic)", true},
    Comparison{"type(b inside {[a:c]}) == type(logic)", true},
    Comparison{"type(b inside {b[3:0]}) == type(bit)", true},
};

constexpr std::array kSelects = {
    Comparison{"type(en[1]) == type(bit)", true},
    Comparison{"type(en[1]) == type(e_t)", false},
    Comparison{"type(psa[1]) == type(ps_t)", true},
    Comparison{"type(psa[1]) == type(logic [10:0])", false},
    Comparison{"type(rp[1]) == type(logic [3:0])", true},
    Comparison{"type(rp[1]) == type(logic signed [3:0])", false},
    Comparison{"type(v[3]) == type(logic)", true},
    Comparison{"type(v[3]) == type(bit)", false},
    Comparison{"type(v[7:4]) == type(logic [3:0])", true},
    Comparison{"type(v[7:4]) == type(logic [4:0])", false},
    Comparison{"type(sv[i +: 4]) == type(logic [3:0])", true},
    Comparison{"type(sv[i +: 4]) == type(logic signed [3:0])", false},
    Comparison{"type(sv[7 -: 3]) == type(logic [2:0])", true},
    Comparison{"type(pk[1]) == type(logic [7:0])", true},
    Comparison{"type(pk[1]) == type(logic [31:0])", false},
    Comparison{"type(pk[2:1]) == type(logic [15:0])", true},
    Comparison{"type(i[0 +: 5]) == type(bit [4:0])", true},
    Comparison{"type(i[0 +: 5]) == type(int)", false},
};

constexpr std::array kMembersAndElements = {
    Comparison{"type(p.g) == type(logic [2:0])", true},
    Comparison{"type(p.g) == type(bit [2:0])", false},
    Comparison{"type(p.f) == type(byte)", true},
    Comparison{"type(p.f) == type(bit [7:0])", false},
    Comparison{"type(p.f[0]) == type(bit)", true},
    Comparison{"type(arr[1]) == type(bit [5:0])", true},
    Comparison{"type(arr[1]) == type(bit [4:0])", false},
    Comparison{"type(arr[1][2]) == type(bit)", true},
};

constexpr std::array kConcatenationsAndConditionals = {
    Comparison{"type({{0{a}}, c}) == type(logic [3:0])", true},
    Comparison{"type({{0{c}}, b}) == type(bit [7:0])", true},
    Comparison{"type({{0{c}}, b}) == type(logic [7:0])", false},
    Comparison{"type({a, b}) == type(bit [15:0])", true},
    Comparison{"type({a, b}) == type(shortint)", false},
    Comparison{"type({2{c}}) == type(logic [7:0])", true},
    Comparison{"type({2{c}}) == type(logic [3:0])", false},
    Comparison{"type({a, c}) == type(logic [11:0])", true},
    Comparison{"type(flag ? a : b) == type(bit [7:0])", true},
    Comparison{"type(flag ? a : b) == type(byte)", false},
    Comparison{"type(flag ? a : s) == type(shortint)", true},
    Comparison{"type(c[0] ? a : b) == type(logic [7:0])", true},
};

constexpr std::array kCasts = {
    Comparison{"type(byte'(b)) == type(byte)", true},
    Comparison{"type(byte'(b)) == type(bit [7:0])", false},
    Comparison{"type(signed'(v)) == type(logic signed [7:0])", true},
    Comparison{"type(signed'(v)) == type(logic [7:0])", false},
    Comparison{"type(unsigned'(a)) == type(bit [7:0])", true},
    Comparison{"type(4'(b)) == type(bit [3:0])", true},
    Comparison{"type(4'(a)) == type(bit signed [3:0])", true},
    Comparison{"type(e_t'(i)) == type(e_t)", true},
    Comparison{"type(e_t'(i)) == type(int)", false},
    Comparison{"type(type(c)'(b)) == type(logic [3:0])", true},
};

constexpr std::array kIncrementsAndAssignments = {
    Comparison{"type(++i) == type(int)", true},
    Comparison{"type(i++) == type(int)", true},
    Comparison{"type(i++) == type(integer)", false},
    Comparison{"type(--i) == type(int)", true},
    Comparison{"type((x += 3)) == type(logic [5:0])", true},
    Comparison{"type((x += 3)) == type(logic [6:0])", false},
    Comparison{"type((x = b)) == type(logic [5:0])", true},
};

constexpr std::array kSystemFunctions = {
    Comparison{"type($bits(x)) == type(integer)", true},
    Comparison{"type($bits(x)) == type(int)", false},
    Comparison{"type($clog2(8)) == type(integer)", true},
    Comparison{"type($signed(v)) == type(logic signed [7:0])", true},
    Comparison{"type($signed(v)) == type(logic [7:0])", false},
    Comparison{"type($unsigned(a)) == type(bit [7:0])", true},
    Comparison{"type($countones(v)) == type(int)", true},
    Comparison{"type($isunknown(v)) == type(bit)", true},
    Comparison{"type($itor(i)) == type(real)", true},
};

constexpr std::array kLiterals = {
    Comparison{"type(4'b1010) == type(logic [3:0])", true},
    Comparison{"type(4'b1010) == type(bit [3:0])", false},
    Comparison{"type(-4'sd3) == type(logic signed [3:0])", true},
    Comparison{"type(-4'sd3) == type(logic [3:0])", false},
    Comparison{"type(5) == type(integer)", true},
    Comparison{"type(5) == type(int)", false},
    Comparison{"type('1) == type(logic)", true},
    Comparison{"type(1.5) == type(real)", true},
    Comparison{"type(1.5) == type(shortreal)", false},
    Comparison{"type(1ns) == type(real)", true},
    Comparison{"type(\"ab\") == type(logic [15:0])", true},
    Comparison{"type(\"ab\") == type(logic [7:0])", false},
};

constexpr std::array kRealOperands = {
    Comparison{"type(b + srl) == type(shortreal)", true},
    Comparison{"type(rt * 2) == type(real)", true},
    Comparison{"type(rl * 2) == type(real)", true},
    Comparison{"type(srl + b) == type(shortreal)", true},
    Comparison{"type(srl + b) == type(real)", false},
    Comparison{"type(srl + rl) == type(real)", true},
    Comparison{"type(rl ** 2) == type(real)", true},
    Comparison{"type(flag ? rl : a) == type(real)", true},
};

constexpr std::array kParametersAndConstants = {
    Comparison{"type(P) == type(byte)", true},
    Comparison{"type(P) == type(bit [7:0])", false},
    Comparison{"type(P + b) == type(bit [7:0])", true},
    Comparison{"type(E1) == type(e_t)", true},
    Comparison{"type(E1) == type(int)", false},
};

constexpr std::array kEnumerationMethods = {
    Comparison{"type(en.first()) == type(e_t)", true},
    Comparison{"type(en.first()) == type(int)", false},
    Comparison{"type(en.last) == type(e_t)", true},
    Comparison{"type(en.next(2)) == type(e_t)", true},
    Comparison{"type(E1.prev()) == type(e_t)", true},
    Comparison{"type(en.num()) == type(int)", true},
    Comparison{"type(en.num) == type(e_t)", false},
    Comparison{"type(en.name()) == type(string)", true},
    Comparison{"type(en.name()) == type(int)", false},
};

constexpr std::array kStringMethods = {
    Comparison{"type(str.len()) == type(int)", true},
    Comparison{"type(str.len) == type(integer)", false},
    Comparison{"type(str.compare(\"a\")) == type(int)", true},
    Comparison{"type(str.icompare(str)) == type(int)", true},
    Comparison{"type(str.getc(0)) == type(byte)", true},
    Comparison{"type(str.getc(0)) == type(bit [7:0])", false},
    Comparison{"type(str.toupper()) == type(string)", true},
    Comparison{"type(str.tolower) == type(string)", true},
    Comparison{"type(str.substr(0, 1)) == type(string)", true},
    Comparison{"type(str.atoi()) == type(integer)", true},
    Comparison{"type(str.atohex()) == type(int)", false},
    Comparison{"type(str.atooct()) == type(integer)", true},
    Comparison{"type(str.atobin()) == type(integer)", true},
    Comparison{"type(str.atoreal()) == type(real)", true},
    Comparison{"type(str.tolower().len()) == type(int)", true},
};

constexpr std::array kArrayMethods = {
    Comparison{"type(arr.unique().size()) == type(int)", true},
    Comparison{"type(dyn.size()) == type(int)", true},
    Comparison{"type(dyn.size) == type(integer)", false},
    Comparison{"type(que.size()) == type(int)", true},
    Comparison{"type(aa.size()) == type(int)", true},
    Comparison{"type(aa.num()) == type(int)", true},
    Comparison{"type(aa.exists(\"k\")) == type(int)", true},
    Comparison{"type(aa.exists(\"k\")) == type(bit)", false},
    Comparison{"type(aa.first(str)) == type(int)", true},
    Comparison{"type(aa.last(str)) == type(int)", true},
    Comparison{"type(aa.next(str)) == type(int)", true},
    Comparison{"type(aa.prev(str)) == type(int)", true},
    Comparison{"type(que.pop_front()) == type(int)", true},
    Comparison{"type(bq.pop_back()) == type(byte)", true},
    Comparison{"type(bq.pop_back()) == type(int)", false},
};

constexpr std::array kReductionMethods = {
    Comparison{"type(ia.sum with (item + i)) == type(int)", true},
    Comparison{"type(m.sum with (item[0])) == type(int)", true},
    Comparison{"type(fq.sum with (item.size())) == type(int)", true},
    Comparison{"type(fq.sum with (item.size())) == type(integer)", false},
    Comparison{"type(ea.sum with (item.num())) == type(int)", true},
    Comparison{"type(ea.sum with (item.index)) == type(int)", true},
    Comparison{"type(ea.sum with (item.index)) == type(ea[0])", false},
    Comparison{"type(pse.sum with (item.index)) == type(int)", true},
    Comparison{"type(pse.sum with (item.f)) == type(byte)", true},
    Comparison{"type(pse.sum with (item.g)) == type(logic [2:0])", true},
    Comparison{"type(pse.sum with (item.g)) == type(bit [2:0])", false},
    Comparison{"type(ia.sum with (item.index())) == type(int)", true},
    Comparison{"type(ai.sum(x, ix) with (x.ix)) == type(byte)", true},
    Comparison{"type(ai.sum(x, ix) with (x.ix())) == type(byte)", true},
    Comparison{"type(ai.sum(x, ix) with (x.ix)) == type(int)", false},
    Comparison{"type(arr.sum(, ix) with (item)) == type(bit [5:0])", true},
    Comparison{
        "type(am.sum with (item.sum(y) with (item.index))) == type(byte)",
        true},
    Comparison{"type(am.sum with (item.sum(y) with (y.index))) == type(int)",
               true},
    Comparison{"type(ia.sum()) == type(shortint)", true},
    Comparison{"type(ia.sum()) == type(int)", false},
    Comparison{"type(ia.product) == type(shortint)", true},
    Comparison{"type(arr.and()) == type(bit [5:0])", true},
    Comparison{"type(arr.or()) == type(logic [5:0])", false},
    Comparison{"type(dyn.xor()) == type(int)", true},
    Comparison{"type(que.sum with (item[0])) == type(bit)", true},
    Comparison{"type(arr.sum with (int'(item))) == type(int)", true},
    Comparison{"type(arr.sum with (int'(item))) == type(bit [5:0])", false},
    Comparison{"type(arr.product(x) with (x[1:0])) == type(bit [1:0])", true},
    Comparison{"type(ia.sum with (item.index)) == type(int)", true},
    Comparison{"type(ia.sum with (item.index)) == type(shortint)", false},
    Comparison{"type(ai.sum with (item.index)) == type(byte)", true},
    Comparison{"type(ai.sum with (item.index)) == type(int)", false},
    Comparison{"type(ab.sum with (item.index)) == type(bit [3:0])", true},
    Comparison{"type(ab.sum with (item.index)) == type(logic [3:0])", false},
};

constexpr std::array kSubroutineCalls = {
    Comparison{"type(pk::pf()) == type(shortint)", true},
    Comparison{"type(pk::pf()) == type(int)", false},
    Comparison{"type(pf()) == type(shortint)", true},
    Comparison{"type(uf()) == type(byte)", true},
    Comparison{"type(uf()) == type(bit [7:0])", false},
    Comparison{"type(md(1)) == type(shortreal)", true},
    Comparison{"type(md(1)) == type(real)", false},
    Comparison{"type(pk::pd()) == type(longint)", true},
    Comparison{"type(ud()) == type(real)", true},
};

constexpr std::array kUnpackedArrays = {
    Comparison{"type(u) == type(u)", true},
    Comparison{"type(u) == type(un)", true},
    Comparison{"type(u) == type(u_t)", true},
    Comparison{"type(u) == type(ur_t)", true},
    Comparison{"type(u) == type(ua_t)", true},
    Comparison{"type(u) == type(ud_t)", false},
    Comparison{"type(u) == type(ub_t)", false},
    Comparison{"type(u) == type(logic [3:0])", false},
    Comparison{"type(m[0]) == type(i3_t)", true},
    Comparison{"type(m[1]) == type(m[0])", true},
    Comparison{"type(m[0]) == type(i3r_t)", false},
    Comparison{"type(m) == type(i23_t)", true},
    Comparison{"type(m) == type(i3_t)", false},
    Comparison{"type(dyn) == type(dyn_t)", true},
    Comparison{"type(dyn) == type(iq_t)", false},
    Comparison{"type(dyn) == type(int)", false},
    Comparison{"type(que) == type(iq_t)", true},
    Comparison{"type(que) == type(dyn_t)", false},
    Comparison{"type(aa) == type(aas_t)", true},
    Comparison{"type(aa) == type(aai_t)", false},
    Comparison{"type(ai) == type(aas_t)", false},
};

constexpr std::array kArrayLocators = {
    Comparison{"type(arr.find with (item > 1)) == type(b6q_t)", true},
    Comparison{"type(arr.find with (item > 1)) == type(bit [5:0])", false},
    Comparison{"type(arr.find_first with (item > 1)) == type(b6q_t)", true},
    Comparison{"type(arr.find_last(x) with (x > 1)) == type(b6q_t)", true},
    Comparison{"type(arr.min()) == type(b6q_t)", true},
    Comparison{"type(arr.max) == type(b6q_t)", true},
    Comparison{"type(arr.unique()) == type(b6q_t)", true},
    Comparison{"type(arr.unique()) == type(iq_t)", false},
    Comparison{"type(bq.find with (item > 1)) == type(bq_t)", true},
    Comparison{"type(m.unique with (item[0])) == type(i3q_t)", true},
    Comparison{"type(arr.find_index with (item > 1)) == type(iq_t)", true},
    Comparison{"type(arr.find_index with (item > 1)) == type(b6q_t)", false},
    Comparison{"type(arr.find_first_index with (item > 1)) == type(iq_t)",
               true},
    Comparison{"type(arr.find_last_index with (item > 1)) == type(iq_t)", true},
    Comparison{"type(arr.unique_index()) == type(iq_t)", true},
    Comparison{"type(ai.find_index with (item > 1)) == type(bq_t)", true},
    Comparison{"type(ai.find_index with (item > 1)) == type(iq_t)", false},
};

constexpr std::array kClassHandles = {
    Comparison{"type(h) == type(C)", true},
    Comparison{"type(h) == type(D)", false},
    Comparison{"type(dh) == type(D)", true},
    Comparison{"type(dh) == type(C)", false},
    Comparison{"type(h) == type(c_t)", true},
    Comparison{"type(kh) == type(pk::KC)", true},
    Comparison{"type(kh) == type(C)", false},
    Comparison{"type(p8) == type(PC #(8))", true},
    Comparison{"type(p8) == type(PC #(16))", false},
    Comparison{"type(p8) == type(PC #(8, byte))", true},
    Comparison{"type(p8) == type(pc8_t)", true},
    Comparison{"type(p8) == type(p8i)", false},
    Comparison{"type(p8i) == type(PC #(8, int))", true},
    Comparison{"type(pd) == type(PC #())", true},
    Comparison{"type(pd) == type(PC #(4))", true},
    Comparison{"type(pd) == type(p8)", false},
};

constexpr std::array kClassMembers = {
    Comparison{"type(h.index()) == type(byte)", true},
    Comparison{"type(h.min()) == type(shortint)", true},
    Comparison{"type(ia.sum with (h.index())) == type(byte)", true},
    Comparison{"type(h.x) == type(byte)", true},
    Comparison{"type(h.x) == type(bit [7:0])", false},
    Comparison{"type(dh.x) == type(byte)", true},
    Comparison{"type(dh.z) == type(int)", true},
    Comparison{"type(h.y) == type(u_t)", true},
    Comparison{"type(h.y) == type(logic [3:0])", false},
    Comparison{"type(kh.kv) == type(shortint)", true},
    Comparison{"type(p8.w) == type(logic [7:0])", true},
    Comparison{"type(p8.w) == type(logic [3:0])", false},
    Comparison{"type(pd.w) == type(logic [3:0])", true},
    Comparison{"type(p8i.t) == type(int)", true},
    Comparison{"type(pd.t) == type(byte)", true},
    Comparison{"type(h.f()) == type(shortint)", true},
    Comparison{"type(h.f()) == type(int)", false},
    Comparison{"type(dh.f()) == type(shortint)", true},
    Comparison{"type(dh.vf()) == type(real)", true},
    Comparison{"type(h.sf()) == type(bit [2:0])", true},
    Comparison{"type(C::sf()) == type(bit [2:0])", true},
    Comparison{"type(C::sf()) == type(logic [2:0])", false},
    Comparison{"type(D::sf()) == type(bit [2:0])", true},
    Comparison{"type(dh.sf()) == type(logic [2:0])", false},
    Comparison{"type(pk::KC::ksf()) == type(longint)", true},
    Comparison{"type(pk::KC::ksf()) == type(int)", false},
    Comparison{"type(pk::KD::ksf()) == type(longint)", true},
};

struct ComparisonGroup {
  const char* name;
  std::span<const Comparison> comparisons;
  bool procedural_only = false;
};

constexpr std::array kGroups = {
    ComparisonGroup{"arithmetic", kArithmetic},
    ComparisonGroup{"bitwise and shift", kBitwiseAndShift},
    ComparisonGroup{"one-bit results", kOneBitResults},
    ComparisonGroup{"selects", kSelects},
    ComparisonGroup{"members and elements", kMembersAndElements},
    ComparisonGroup{"concatenations and conditionals",
                    kConcatenationsAndConditionals},
    ComparisonGroup{"casts", kCasts},
    ComparisonGroup{"increments and assignments", kIncrementsAndAssignments,
                    true},
    ComparisonGroup{"system functions", kSystemFunctions},
    ComparisonGroup{"literals", kLiterals},
    ComparisonGroup{"real operands", kRealOperands},
    ComparisonGroup{"parameters and constants", kParametersAndConstants},
    ComparisonGroup{"enumeration methods", kEnumerationMethods},
    ComparisonGroup{"string methods", kStringMethods},
    ComparisonGroup{"array methods", kArrayMethods},
    ComparisonGroup{"reduction methods", kReductionMethods},
    ComparisonGroup{"subroutine calls", kSubroutineCalls},
    ComparisonGroup{"unpacked arrays", kUnpackedArrays},
    ComparisonGroup{"array locators", kArrayLocators},
    ComparisonGroup{"class handles", kClassHandles},
    ComparisonGroup{"class members", kClassMembers},
};

enum class Place : std::uint8_t {
  kProceduralIf,
  kContinuousAssignment,
  kGenerateIf,
  kParam
};

std::string ModuleComparing(std::span<const Comparison> group, Place place) {
  const size_t kCount = group.size();
  std::string src = std::format("{}module t;\n{}  bit [{}:0] r;\n",
                                kOutsideTheModule, kOperands, kCount - 1);
  std::string listed;
  std::string body;
  for (size_t k = 0; k < kCount; ++k) {
    const std::string_view kText = group[k].text;
    const std::string kBit = std::format("r[{}]", kCount - 1 - k);
    const std::string_view kSeparator = k == 0 ? "" : ", ";
    switch (place) {
      case Place::kProceduralIf:
        body += std::format("    if ({}) {} = 1'b1;\n", kText, kBit);
        break;
      case Place::kContinuousAssignment:
        listed += std::format("{}{}", kSeparator, kText);
        break;
      case Place::kGenerateIf:
        src += std::format(
            "  if ({0}) begin : g{1} initial {2} = 1'b1; end\n"
            "  else begin : h{1} initial {2} = 1'b0; end\n",
            kText, k, kBit);
        break;
      default:
        src += std::format("  localparam bit L{} = {};\n", k, kText);
        listed += std::format("{}L{}", kSeparator, k);
        break;
    }
  }
  if (place == Place::kProceduralIf)
    src += std::format("  initial begin\n{}  end\n", body);
  if (place == Place::kContinuousAssignment)
    src += std::format("  assign r = {{{}}};\n", listed);
  if (place == Place::kParam)
    src += std::format("  initial r = {{{}}};\n", listed);
  return src + "endmodule\n";
}

uint64_t ExpectedBits(std::span<const Comparison> group) {
  uint64_t bits = 0;
  for (const Comparison& comparison : group) {
    bits = (bits << 1U) | (comparison.holds ? 1u : 0u);
  }
  return bits;
}

void ExpectEveryGroupAt(Place place) {
  for (const ComparisonGroup& group : kGroups) {
    if (group.procedural_only && place != Place::kProceduralIf) continue;
    SCOPED_TRACE(group.name);
    EXPECT_EQ(RunAndGet(ModuleComparing(group.comparisons, place), "r"),
              ExpectedBits(group.comparisons));
  }
}

TEST(TypeOfExpressionCompareSim, ComparisonInAProceduralIf) {
  ExpectEveryGroupAt(Place::kProceduralIf);
}

TEST(TypeOfExpressionCompareSim, ComparisonInAContinuousAssignment) {
  ExpectEveryGroupAt(Place::kContinuousAssignment);
}

TEST(TypeOfExpressionCompareSim, ComparisonSelectsAGenerateBranch) {
  ExpectEveryGroupAt(Place::kGenerateIf);
}

TEST(TypeOfExpressionCompareSim, ComparisonSetsAParameter) {
  ExpectEveryGroupAt(Place::kParam);
}

TEST(TypeOfExpressionCompareSim, ComparedExpressionIsNotEvaluated) {
  const std::string kSrc =
      "module t;\n"
      "  int i = 5;\n"
      "  logic [5:0] x = 1;\n"
      "  bit [1:0] r;\n"
      "  initial r = {type(i++) == type(int), type((x += 3)) == type(int)};\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(kSrc, "r"), 0b10u);
  EXPECT_EQ(RunAndGet(kSrc, "i"), 5u);
  EXPECT_EQ(RunAndGet(kSrc, "x"), 1u);
}

TEST(TypeOfExpressionCompareSim, ComparedMethodCallIsNotEvaluated) {
  const std::string kSrc =
      "module t;\n"
      "  int que [$] = {1, 2};\n"
      "  bit r;\n"
      "  int n;\n"
      "  initial begin\n"
      "    r = type(que.pop_front()) == type(int);\n"
      "    n = que.size();\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(kSrc, "r"), 1u);
  EXPECT_EQ(RunAndGet(kSrc, "n"), 2u);
}

TEST(TypeOfExpressionCompareSim, OperandOfAGenerateBlockIsTypedInTheBlock) {
  const std::string kSrc =
      "module t;\n"
      "  wire [7:0] n;\n"
      "  bit [2:0] r;\n"
      "  if (1) begin : g\n"
      "    wire [0:3] n;\n"
      "    initial r = {type(n[0:1]) == type(logic [1:0]),\n"
      "                 type(n + n) == type(logic [3:0]),\n"
      "                 type(n + n) == type(logic [7:0])};\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(kSrc, "r"), 0b110u);
}

TEST(TypeOfExpressionDeclarationSim, DeclarationTakesTheSelfDeterminedType) {
  const std::string kSrc =
      "module t;\n"
      "  byte a;\n"
      "  bit [7:0] b;\n"
      "  logic [3:0] c;\n"
      "  shortint s;\n"
      "  real rl;\n"
      "  var type(a + b) d;\n"
      "  var type(a + s) e;\n"
      "  var type(a + c) f;\n"
      "  var type({a, b}) h;\n"
      "  var type(rl * 2) g;\n"
      "  bit [18:0] r;\n"
      "  initial begin\n"
      "    d = 'x;\n"
      "    e = -1;\n"
      "    f = 'x;\n"
      "    h = 'x;\n"
      "    g = 1.25;\n"
      "    r = {$isunknown(d), e < 0, $isunknown(f), $isunknown(h),\n"
      "         5'($bits(d)), 5'($bits(e)), 5'($bits(h))};\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(kSrc, "r"), 0b0110'01000'10000'10000u);
  EXPECT_EQ(RunAndGetReal(kSrc, "g"), 1.25);
}

TEST(TypeOfExpressionDeclarationSim, DeclarationTakesACallsType) {
  const std::string kSrc =
      "package pk;\n"
      "  function automatic shortint pf(); return 0; endfunction\n"
      "endpackage\n"
      "module t;\n"
      "  import \"DPI-C\" function real md();\n"
      "  string str;\n"
      "  byte bq [$];\n"
      "  typedef enum logic [2:0] {A, B} e_t;\n"
      "  e_t en;\n"
      "  var type(str.len()) d;\n"
      "  var type(bq.pop_front()) e;\n"
      "  var type(en.next()) f;\n"
      "  var type(pk::pf()) g;\n"
      "  var type(md()) h;\n"
      "  bit [24:0] r;\n"
      "  initial begin\n"
      "    d = 'x;\n"
      "    e = -1;\n"
      "    h = 1.25;\n"
      "    r = {$isunknown(d), 6'($bits(d)), e < 0, 6'($bits(e)),\n"
      "         6'($bits(f)), 5'($bits(g))};\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(kSrc, "r"), 0b0'100000'1'001000'000011'10000u);
  EXPECT_EQ(RunAndGetReal(kSrc, "h"), 1.25);
}

struct DeclaredArray {
  const char* operand;
  const char* probe;
  uint64_t expected;
  uint64_t initial_size;
  const char* element_size;
  bool variable_size;
};

constexpr std::array kDeclaredArrays = {
    DeclaredArray{"u", "n = $size(d) * 10 + $bits(d[0]);", 24, 2, "$size(d, 2)",
                  false},
    DeclaredArray{"m[0]", "n = $size(d) * 100 + $bits(d[0]);", 332, 3,
                  "$size(d, 2)", false},
    DeclaredArray{"m", "n = $size(d) * 10 + $size(d, 2);", 23, 2, "$size(d, 2)",
                  false},
    DeclaredArray{"dyn", "d = new[3]; n = d.size();", 3, 0, "$size(d[0])",
                  true},
    DeclaredArray{"que", "d.push_back(1); d.push_back(2); n = d.size();", 2, 0,
                  "$size(d[0])", true},
    DeclaredArray{"aa", "d[\"a\"] = 1; d[\"b\"] = 2; n = d.num();", 2, 0,
                  nullptr, true},
    DeclaredArray{"arr.find with (item > 1)",
                  "d.push_back(1); n = d.size() * 10 + $bits(d[0]);", 16, 0,
                  "$size(d[0])", true},
    DeclaredArray{"arr.find_index with (item > 1)",
                  "d.push_back(1); n = d.size() * 100 + $bits(d[0]);", 132, 0,
                  "$size(d[0])", true},
};

struct DeclarationPlace {
  const char* text;
  bool in_procedure;
};

constexpr std::array kDeclarationPlaces = {
    DeclarationPlace{"  {0}\n  initial begin {1} end\n", false},
    DeclarationPlace{"  initial begin {0} {1} end\n", true},
    DeclarationPlace{"  function automatic void f(); {0} {1} endfunction\n"
                     "  initial f();\n",
                     true},
    DeclarationPlace{"  if (1) begin : g {0} initial begin {1} end end\n",
                     false},
};

std::string ModuleDeclaring(std::string_view place,
                            const std::string& declaration,
                            const std::string& probe) {
  return std::format(
      "{}module t;\n{}  int n;\n{}endmodule\n", kOutsideTheModule, kOperands,
      std::vformat(place, std::make_format_args(declaration, probe)));
}

bool ProbesOwnDimension(const DeclarationPlace& place,
                        const DeclaredArray& array) {
  return array.element_size != nullptr &&
         !(array.variable_size && place.in_procedure);
}

TEST(TypeOfExpressionDeclarationSim, DeclarationTakesAnUnpackedArrayType) {
  for (const DeclarationPlace& place : kDeclarationPlaces) {
    for (const DeclaredArray& array : kDeclaredArrays) {
      const std::string kSrc = ModuleDeclaring(
          place.text, std::format("var type({}) d;", array.operand),
          array.probe);
      SCOPED_TRACE(kSrc);
      EXPECT_EQ(RunAndGet(kSrc, "n"), array.expected);
      if (!ProbesOwnDimension(place, array)) continue;
      const std::string kOwnSrc = ModuleDeclaring(
          place.text, std::format("var type({}) d [3];", array.operand),
          std::format("n = $size(d) * 1000 + {};", array.element_size));
      SCOPED_TRACE(kOwnSrc);
      EXPECT_EQ(RunAndGet(kOwnSrc, "n"), 3000 + array.initial_size);
    }
  }
}

struct DeclaredClassValue {
  const char* operand;
  const char* probe;
  uint64_t expected;
};

constexpr std::array kDeclaredClassValues = {
    DeclaredClassValue{"h", "d = new; d.x = 5; n = d.x;", 5},
    DeclaredClassValue{"dh", "d = new; d.z = 7; n = d.z + d.x;", 7},
    DeclaredClassValue{"p8", "d = new; n = $bits(d.w);", 8},
    DeclaredClassValue{"h.x", "d = -1; n = $bits(d) * 10 + (d < 0);", 81},
    DeclaredClassValue{"dh.z", "n = $bits(d);", 32},
    DeclaredClassValue{"h.y", "n = $size(d) * 10 + $bits(d[0]);", 24},
    DeclaredClassValue{"kh.kv", "n = $bits(d);", 16},
    DeclaredClassValue{"p8.w", "n = $bits(d);", 8},
    DeclaredClassValue{"p8i.t", "n = $bits(d);", 32},
    DeclaredClassValue{"h.f()", "d = -1; n = $bits(d) * 10 + (d < 0);", 161},
    DeclaredClassValue{"dh.vf()", "d = 1.5; n = d * 2;", 3},
    DeclaredClassValue{"h.sf()", "d = -1; n = $bits(d) * 10 + d;", 37},
    DeclaredClassValue{"C::sf()", "d = -1; n = $bits(d) * 10 + d;", 37},
    DeclaredClassValue{"pk::KC::ksf()", "n = $bits(d);", 64},
};

TEST(TypeOfExpressionDeclarationSim, DeclarationTakesAClassValuesType) {
  for (const DeclarationPlace& place : kDeclarationPlaces) {
    for (const DeclaredClassValue& value : kDeclaredClassValues) {
      const std::string kSrc = ModuleDeclaring(
          place.text, std::format("var type({}) d;", value.operand),
          value.probe);
      SCOPED_TRACE(kSrc);
      EXPECT_EQ(RunAndGet(kSrc, "n"), value.expected);
    }
  }
}

TEST(TypeOfExpressionCompareSim, ACastToAConstantOrToAPackagesType) {
  const std::string kSrc =
      "package pk;\n"
      "  typedef logic [4:0] pt;\n"
      "endpackage\n"
      "module t;\n"
      "  typedef struct packed { byte f; logic [2:0] g; } ps_t;\n"
      "  localparam ps_t PS = '{f: 3, g: 2};\n"
      "  localparam byte P = 3;\n"
      "  localparam byte W = 8;\n"
      "  bit [7:0] b;\n"
      "  bit [3:0] r;\n"
      "  initial begin\n"
      "    if (type(P'(b)) == type(bit [2:0])) r[0] = 1;\n"
      "    if (type(pk::pt'(b)) == type(logic [4:0])) r[1] = 1;\n"
      "    if (type(PS.g'(b)) == type(bit [1:0])) r[2] = 1;\n"
      "    if (type(W'(b)) == type(bit [7:0])) r[3] = 1;\n"
      "  end\n"
      "endmodule\n"
      "typedef bit [7:0] W;\n";
  EXPECT_EQ(RunAndGet(kSrc, "r"), 15u);
}

TEST(TypeOfExpressionDeclarationSim, ACastToATypeReferenceInAPackageFunction) {
  const std::string kSrc =
      "package p;\n"
      "  function automatic int f();\n"
      "    logic a;\n"
      "    var type(type(a)'(1'b0)) b;\n"
      "    return $bits(b);\n"
      "  endfunction\n"
      "endpackage\n"
      "module t;\n"
      "  int r;\n"
      "  initial r = p::f();\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(kSrc, "r"), 1u);
}

TEST(TypeOfExpressionDeclarationSim, InsideAnOpenRangeOrAnArrayIsOneBit) {
  const std::string kSrc =
      "module t;\n"
      "  byte a;\n"
      "  bit [7:0] b;\n"
      "  bit [5:0] arr [4];\n"
      "  var type(b inside {[a:$]}) v;\n"
      "  var type(b inside {arr}) w;\n"
      "  int r;\n"
      "  initial r = $bits(v) * 10 + $bits(w);\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(kSrc, "r"), 11u);
}

TEST(TypeOfExpressionCompareSim, AnEscapedTypeKeywordIsAnOrdinaryName) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  localparam int \\byte = 8;\n"
                      "  byte b;\n"
                      "  bit r;\n"
                      "  initial if (type(\\byte '(b)) ==\n"
                      "              type(bit signed [7:0])) r = 1;\n"
                      "endmodule\n",
                      "r"),
            1u);
}

TEST(TypeOfExpressionDeclarationSim, ATypeComparisonAndAMinTypMaxHaveTypes) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  byte a;\n"
                      "  shortint s;\n"
                      "  var type(type(a) == type(s)) v;\n"
                      "  var type((a:a:a)) w;\n"
                      "  int r;\n"
                      "  initial begin\n"
                      "    w = -1;\n"
                      "    r = $bits(v) * 100 + $bits(w) * 10 + (w < 0);\n"
                      "  end\n"
                      "endmodule\n",
                      "r"),
            181u);
}

TEST(TypeOfExpressionCompareSim, AnIndexLocatorGivesAQueueOfTheIndexType) {
  EXPECT_EQ(RunAndGet("class C; endclass\n"
                      "module t;\n"
                      "  typedef byte idx_t;\n"
                      "  typedef byte bq_t [$];\n"
                      "  typedef C cq_t [$];\n"
                      "  int ai [idx_t];\n"
                      "  int ac [C];\n"
                      "  bit [1:0] r;\n"
                      "  initial begin\n"
                      "    r[1] = type(ai.unique_index()) == type(bq_t);\n"
                      "    r[0] = type(ac.unique_index()) == type(cq_t);\n"
                      "  end\n"
                      "endmodule\n",
                      "r"),
            3u);
}

TEST(TypeOfExpressionCompareSim, ASampledValueHasTheTypeOfItsArgument) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [7:0] v;\n"
                      "  bit [1:0] r;\n"
                      "  initial begin\n"
                      "    r[1] = type($sampled(v)) == type(logic [7:0]);\n"
                      "    r[0] = type($sampled(v)) == type(bit [7:0]);\n"
                      "  end\n"
                      "endmodule\n",
                      "r"),
            2u);
}

TEST(TypeOfExpressionCompareSim, AVariableOfTheTypeOfIsunboundedIsOneBitWide) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  parameter int P = 4;\n"
                      "  var type($isunbounded(P)) v;\n"
                      "  int n;\n"
                      "  initial n = $bits(v);\n"
                      "endmodule\n",
                      "n"),
            1u);
}

}  // namespace
