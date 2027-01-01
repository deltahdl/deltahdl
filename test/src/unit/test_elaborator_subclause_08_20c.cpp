#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

namespace {

constexpr std::string_view kArgument =
    "virtual method override argument 'a' has mismatched type";
constexpr std::string_view kReturn =
    "virtual method override has mismatched return type";

struct Mismatch {
  uint32_t line;
  std::string_view report;
};

void ExpectMismatches(const std::string& source,
                      const std::vector<Mismatch>& mismatches) {
  ElabFixture f;
  ElaborateSrc(source, f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), mismatches.size());
  for (const auto& [kLine, kReport] : mismatches) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kReport, kLine, "8.20"))
        << kLine;
  }
}

TEST(OverrideOnceElaborated, AModulesTypeParameterIsJudgedInEachInstance) {
  ExpectMismatches(R"(class x_t;
endclass
class y_t extends x_t;
endclass
class o_t;
endclass
module m;
  parameter type T = int;
  parameter type H = x_t;
  class b_t;
    virtual function void f(T a);
    endfunction
    virtual function void g(H a);
    endfunction
    virtual function H r();
      return null;
    endfunction
  endclass
  class d_t extends b_t;
    virtual function void f(int a);
    endfunction
    virtual function void g(x_t a);
    endfunction
    virtual function y_t r();
      return null;
    endfunction
  endclass
  class e_t extends b_t;
    virtual function void f(T a);
    endfunction
    virtual function void g(H a);
    endfunction
    virtual function H r();
      return null;
    endfunction
  endclass
endmodule
module t;
  m i();
  m #(.T(byte), .H(o_t)) j();
endmodule
)",
                   {{20, kArgument}, {22, kArgument}, {24, kReturn}});
}

TEST(OverrideOnceElaborated, AModulesDefaultTypeIsTheOneJudged) {
  ExpectMismatches(R"(class x_t;
endclass
class y_t extends x_t;
endclass
module m;
  parameter type T = int;
  parameter type H = x_t;
  class b_t;
    virtual function void f(T a);
    endfunction
    virtual function void g(H a);
    endfunction
    virtual function H r();
      return null;
    endfunction
  endclass
  class d_t extends b_t;
    virtual function void f(int a);
    endfunction
    virtual function void g(x_t a);
    endfunction
    virtual function y_t r();
      return null;
    endfunction
  endclass
  class e_t extends b_t;
    virtual function void f(byte a);
    endfunction
    virtual function void g(y_t a);
    endfunction
    virtual function int r();
      return 0;
    endfunction
  endclass
endmodule
module t;
  m i();
endmodule
)",
                   {{27, kArgument}, {29, kArgument}, {31, kReturn}});
}

TEST(OverrideOnceElaborated, AReturnedClassMayExtendItsModulesType) {
  ExpectMismatches(R"(class x_t;
endclass
class o_t;
endclass
class b_t;
  virtual function x_t r();
    return null;
  endfunction
endclass
module m;
  parameter type H = x_t;
  class k_t extends H;
  endclass
  class d_t extends b_t;
    virtual function k_t r();
      return null;
    endfunction
  endclass
endmodule
module n;
  parameter type H = x_t;
  class k_t extends H;
  endclass
  class d_t extends b_t;
    virtual function k_t r();
      return null;
    endfunction
  endclass
endmodule
module t;
  m #(.H(o_t)) i();
  n j();
endmodule
)",
                   {{15, kReturn}});
}

TEST(OverrideOnceElaborated, ATypedefOfAParameterIsJudgedInEachSpecialization) {
  ExpectMismatches(R"(class b_t;
  virtual function void f(int a);
  endfunction
  virtual function int r();
    return 0;
  endfunction
endclass
module t;
  class d_t #(type Y = int) extends b_t; typedef Y q_t; virtual function void f(q_t a); endfunction endclass d_t #(int) d;
  class e_t #(type Y = int) extends b_t; typedef Y q_t; virtual function void f(q_t a); endfunction endclass e_t #(byte) e;
  class g_t #(type Y = int) extends b_t; typedef Y q_t; virtual function q_t r(); return 0; endfunction endclass g_t #(int) g;
  class h_t #(type Y = int) extends b_t; typedef Y q_t; virtual function q_t r(); return 0; endfunction endclass h_t #(byte) h;
endmodule
)",
                   {{10,
                     "virtual method override argument 'a' of 'e_t::f' has "
                     "mismatched type in this specialization"},
                    {12,
                     "virtual method override 'h_t::r' has mismatched return "
                     "type in this specialization"}});
}

TEST(OverrideOnceElaborated, AParameterOfTheClassAroundItIsJudged) {
  ExpectMismatches(R"(class b_t;
  virtual function void f(int a);
  endfunction
endclass
class o_t #(type Y = int);
  class e_t extends b_t;
    virtual function void f(Y a);
    endfunction
  endclass
  e_t h;
endclass
class g_t #(type Y = int);
  class e_t extends b_t;
    virtual function void f(Y a);
    endfunction
  endclass
  e_t h;
endclass
module t;
  o_t #(byte) o;
  g_t #(int) g;
endmodule
)",
                   {{7, kArgument}});
}

TEST(OverrideOnceElaborated, AnOverrideWrongInTwoInstancesIsReportedOnce) {
  ExpectMismatches(R"(module m;
  parameter type Q = int;
  class b_t #(type T = int);
    virtual function void f(T a);
    endfunction
  endclass
  class d_t extends b_t #(byte);
    Q q;
    virtual function void f(int a);
    endfunction
  endclass
  class e_t extends b_t #(byte);
    Q q;
    virtual function void f(byte a);
    endfunction
  endclass
endmodule
module t;
  m i();
  m #(.Q(byte)) j();
endmodule
)",
                   {{9, kArgument}});
}

TEST(OverrideOnceElaborated, APlainTypeOfAGenericClassIsReportedOnce) {
  ExpectMismatches(R"(package p;
  class x_t;
  endclass
endpackage
class y_t extends p::x_t;
endclass
class b_t #(type R = p::x_t);
  virtual function int g();
    return 0;
  endfunction
  virtual function R r();
    return null;
  endfunction
endclass
class d_t #(type T = int) extends b_t;
  virtual function byte g();
    return 0;
  endfunction
  virtual function y_t r();
    return null;
  endfunction
endclass
module t;
  d_t #(int) d;
  d_t #(byte) e;
endmodule
)",
                   {{16, kReturn}});
}

TEST(OverrideOnceElaborated, AnInterfaceClassMetTwiceOnTheWayUpIsFollowedOnce) {
  ExpectMismatches(R"(interface class a_if;
endclass
interface class l_if extends a_if;
endclass
interface class r_if extends a_if;
endclass
interface class lr_if extends l_if, r_if;
endclass
interface class z_if;
endclass
class b_t;
  virtual function a_if f();
    return null;
  endfunction
  virtual function z_if g();
    return null;
  endfunction
endclass
class d_t extends b_t;
  virtual function lr_if f();
    return null;
  endfunction
  virtual function lr_if g();
    return null;
  endfunction
endclass
module t;
  d_t d;
endmodule
)",
                   {{23, kReturn}});
}

TEST(OverrideOnceElaborated, StdClassesAreToldByTheirNames) {
  ExpectMismatches(
      R"(class b_t;
  virtual function process p();
    return null;
  endfunction
  virtual function mailbox q(semaphore s);
    return null;
  endfunction
endclass
class d_t extends b_t;
  virtual function process p();
    return null;
  endfunction
  virtual function mailbox q(semaphore s);
    return null;
  endfunction
endclass
class e_t extends b_t;
  virtual function semaphore p();
    return null;
  endfunction
  virtual function mailbox q(process s);
    return null;
  endfunction
endclass
module t;
  d_t d;
  e_t e;
endmodule
)",
      {{18, kReturn},
       {21, "virtual method override argument 's' has mismatched type"}});
}

TEST(OverrideOnceElaborated, AClassMetAgainWithOtherArgumentsIsFollowed) {
  ExpectMismatches(R"(class a_t;
endclass
class o_t;
endclass
class mix_t #(type P = a_t) extends P;
endclass
interface class i_if #(int N = 0);
endclass
interface class both_if extends i_if #(1), i_if #(2);
  localparam int N = 0;
endclass
class b_t;
  virtual function a_t f();
    return null;
  endfunction
  virtual function i_if #(2) g();
    return null;
  endfunction
endclass
class d_t extends b_t;
  virtual function mix_t #(mix_t #(a_t)) f();
    return null;
  endfunction
  virtual function both_if g();
    return null;
  endfunction
endclass
class e_t extends b_t;
  virtual function mix_t #(mix_t #(o_t)) f();
    return null;
  endfunction
endclass
class h_t extends b_t;
  virtual function i_if #(1) g();
    return null;
  endfunction
endclass
module t;
  d_t d;
  e_t e;
  h_t h;
endmodule
)",
                   {{29, kReturn}, {34, kReturn}});
}

TEST(OverrideOnceElaborated, AMailboxsTypeIsPartOfItsType) {
  ExpectMismatches(
      R"(class b_t;
  virtual function void f(std::process a, mailbox #(int) b);
  endfunction
  virtual function std::semaphore r();
    return null;
  endfunction
endclass
class d_t extends b_t;
  virtual function void f(process a, std::mailbox #(int) b);
  endfunction
  virtual function semaphore r();
    return null;
  endfunction
endclass
class e_t extends b_t;
  virtual function void f(process a, mailbox #(string) b);
  endfunction
  virtual function std::semaphore r();
    return null;
  endfunction
endclass
module t;
  d_t d;
  e_t e;
endmodule
)",
      {{16, "virtual method override argument 'b' has mismatched type"}});
}

TEST(OverrideOnceElaborated, AReferencesTypeIsPartOfItsType) {
  ExpectMismatches(R"(class x_t;
endclass
class y_t;
endclass
class b_t;
  virtual function void f(weak_reference #(x_t) a);
  endfunction
  virtual function mailbox #(int) r();
    return null;
  endfunction
endclass
class d_t extends b_t;
  typedef mailbox #(int) m_t;
  virtual function void f(weak_reference #(x_t) a);
  endfunction
  virtual function m_t r();
    return null;
  endfunction
endclass
class e_t extends b_t;
  virtual function void f(weak_reference #(y_t) a);
  endfunction
  virtual function mailbox #(byte) r();
    return null;
  endfunction
endclass
module t;
  d_t d;
  e_t e;
endmodule
)",
                   {{21, kArgument}, {23, kReturn}});
}

TEST(OverrideOnceElaborated, AClassIsNoBuiltInType) {
  ExpectMismatches(R"(class a_t;
endclass
class b_t #(type T = int);
  virtual function a_t f();
    return null;
  endfunction
  virtual function T g();
  endfunction
  virtual function int h();
    return 0;
  endfunction
  virtual function mailbox r();
    return null;
  endfunction
endclass
class c_t;
  virtual function a_t f();
    return null;
  endfunction
  virtual function int h();
    return 0;
  endfunction
endclass
class d_t extends b_t #(a_t);
  virtual function int f();
    return 0;
  endfunction
  virtual function int g();
    return 0;
  endfunction
  virtual function a_t h();
    return null;
  endfunction
  virtual function a_t r();
    return null;
  endfunction
endclass
class e_t extends c_t;
  virtual function int f();
    return 0;
  endfunction
  virtual function a_t h();
    return null;
  endfunction
endclass
class g_t extends b_t #(a_t);
  virtual function a_t f();
    return null;
  endfunction
  virtual function a_t g();
    return null;
  endfunction
  virtual function int h();
    return 0;
  endfunction
  virtual function mailbox r();
    return null;
  endfunction
endclass
module t;
  d_t d;
  e_t e;
  g_t g;
endmodule
)",
                   {{25, kReturn},
                    {28, kReturn},
                    {31, kReturn},
                    {34, kReturn},
                    {39, kReturn},
                    {42, kReturn}});
}

TEST(OverrideOnceElaborated, ATypeOperatorsTypeIsJudgedInEachInstance) {
  ExpectMismatches(R"(module t;
  parameter type P = byte;
  int i;
  P p;
  class b_t;
    virtual function void f(int a);
    endfunction
    virtual function void g(byte a);
    endfunction
  endclass
  class d_t extends b_t;
    virtual function void f(var type(i) a);
    endfunction
    virtual function void g(var type(p) a);
    endfunction
  endclass
  class e_t extends b_t;
    virtual function void f(var type(p) a);
    endfunction
    virtual function void g(var type(i) a);
    endfunction
  endclass
  d_t d;
  e_t e;
endmodule
)",
                   {{18, kArgument}, {20, kArgument}});
}

TEST(OverrideOnceElaborated, AClassThatOnlyImplementsIsNotDerived) {
  ExpectMismatches(R"(interface class i_if;
endclass
interface class x_if extends i_if;
endclass
class k_t implements i_if;
endclass
class l_t extends k_t;
endclass
class b_t;
  virtual function i_if f();
    return null;
  endfunction
endclass
class c_t extends b_t;
  virtual function i_if f();
    return null;
  endfunction
endclass
class d_t extends b_t;
  virtual function x_if f();
    return null;
  endfunction
endclass
class e_t extends b_t;
  virtual function k_t f();
    return null;
  endfunction
endclass
class g_t extends b_t;
  virtual function l_t f();
    return null;
  endfunction
endclass
module t;
  i_if h;
  k_t k = new;
  c_t c;
  d_t d;
  e_t e;
  g_t g;
  initial h = k;
endmodule
)",
                   {{25, kReturn}, {30, kReturn}});
}

TEST(OverrideOnceElaborated, AnInterfaceClassIsFollowedThroughItsTypedef) {
  ExpectMismatches(R"(interface class i_if #(int N = 0);
endclass
typedef i_if #(1) one_if;
typedef i_if #(2) two_if;
interface class x_if extends one_if;
endclass
interface class y_if extends two_if;
endclass
class k_t implements one_if;
endclass
class b_t;
  virtual function i_if #(1) f();
    return null;
  endfunction
  virtual function i_if #(1) g();
    return null;
  endfunction
endclass
class d_t extends b_t;
  virtual function x_if f();
    return null;
  endfunction
  virtual function k_t g();
    return null;
  endfunction
endclass
class e_t extends b_t;
  virtual function y_if f();
    return null;
  endfunction
endclass
module t;
  d_t d;
  e_t e;
endmodule
)",
                   {{23, kReturn}, {28, kReturn}});
}

TEST(OverrideOnceElaborated, AnExpressionsTypeIsHeldAgainstThePrototypes) {
  ExpectMismatches(R"(class base_t;
  virtual function void f(int a);
  endfunction
  virtual function void g(int a);
  endfunction
  virtual function int h();
    return 0;
  endfunction
  virtual function int k();
    return 0;
  endfunction
endclass
module t;
  int i;
  byte b;
  class over_t extends base_t;
    virtual function void f(var type(i + i) a);
    endfunction
    virtual function void g(var type(b + b) a);
    endfunction
    virtual function type(i + i) h();
      return 0;
    endfunction
    virtual function type(b + b) k();
      return 0;
    endfunction
  endclass
endmodule
)",
                   {{19, kArgument}, {24, kReturn}});
}

TEST(OverrideOnceElaborated, AnInterfaceClassAboveADiamondIsReached) {
  ExpectMismatches(R"(interface class z_t;
endclass
interface class r_t extends z_t;
endclass
interface class a_t extends r_t;
endclass
interface class l_t extends a_t;
endclass
interface class m_t extends a_t;
endclass
interface class e_t extends l_t, m_t;
endclass
interface class g_t #(type T = int);
endclass
typedef g_t #(int) gi_t;
interface class q_t extends r_t, gi_t;
endclass
class base_t;
  virtual function z_t f();
    return null;
  endfunction
  virtual function g_t #(int) g();
    return null;
  endfunction
  virtual function g_t #(byte) h();
    return null;
  endfunction
endclass
class over_t extends base_t;
  virtual function e_t f();
    return null;
  endfunction
  virtual function q_t g();
    return null;
  endfunction
  virtual function q_t h();
    return null;
  endfunction
endclass
module t;
  over_t o = new;
endmodule
)",
                   {{36, kReturn}});
}

TEST(OverrideOnceElaborated, ABuiltInClassIsReachedThroughItsExtensions) {
  ExpectMismatches(R"(class s_t extends semaphore;
endclass
class u_t extends s_t;
endclass
class m_t extends mailbox #(int);
endclass
class base_t;
  virtual function semaphore a();
    return null;
  endfunction
  virtual function semaphore b();
    return null;
  endfunction
  virtual function mailbox #(int) c();
    return null;
  endfunction
  virtual function mailbox #(byte) d();
    return null;
  endfunction
  virtual function mailbox e();
    return null;
  endfunction
endclass
class over_t extends base_t;
  virtual function s_t a();
    return null;
  endfunction
  virtual function u_t b();
    return null;
  endfunction
  virtual function m_t c();
    return null;
  endfunction
  virtual function m_t d();
    return null;
  endfunction
  virtual function s_t e();
    return null;
  endfunction
endclass
module t;
  over_t o = new;
endmodule
)",
                   {{34, kReturn}, {37, kReturn}});
}

}  // namespace
