#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(SpecializedOverrides, TheBasesTypeParameterIsTheOneItsClassIsGiven) {
  ElabFixture f;
  ElaborateSrc(R"(class k_t;
endclass
class d_t extends k_t;
endclass
class base_t #(type T = int);
  virtual function void f(T a);
  endfunction
  virtual function T g();
  endfunction
endclass
class like_t extends base_t #(logic);
  virtual function void f(logic a);
  endfunction
  virtual function logic g();
  endfunction
endclass
class unlike_t extends base_t #(logic);
  virtual function void f(int a);
  endfunction
  virtual function int g();
  endfunction
endclass
class default_t extends base_t;
  virtual function void f(int a);
  endfunction
  virtual function int g();
  endfunction
endclass
class off_default_t extends base_t;
  virtual function void f(logic a);
  endfunction
  virtual function logic g();
  endfunction
endclass
class derived_t extends base_t #(k_t);
  virtual function void f(k_t a);
  endfunction
  virtual function d_t g();
  endfunction
endclass
class narrowed_t extends base_t #(k_t);
  virtual function void f(d_t a);
  endfunction
  virtual function k_t g();
  endfunction
endclass
module t;
endmodule
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 5U);
  for (const uint32_t kLine : {18U, 30U, 42U}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "virtual method override argument 'a' has mismatched type", kLine,
        "8.20"))
        << kLine;
  }
  for (const uint32_t kLine : {20U, 32U}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "virtual method override has mismatched return type", kLine, "8.20"))
        << kLine;
  }
}

TEST(SpecializedOverrides,
     AParameterHandedToTheBaseIsJudgedInEachSpecialization) {
  ElabFixture f;
  ElaborateSrc(R"(class base_t #(type T = int);
  virtual function void f(T a);
  endfunction
endclass
class same_t #(type P = int) extends base_t #(P);
  virtual function void f(P a);
  endfunction
endclass
class fixed_t #(type P = int) extends base_t #(P);
  virtual function void f(int a);
  endfunction
endclass
module t;
  same_t #(int) a;
  same_t #(logic) b;
  fixed_t #(int) c;
  fixed_t #(logic) d;
  fixed_t #() e;
endmodule
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "virtual method override argument 'a' of 'fixed_t::f' has "
                    "mismatched type in this specialization",
                    17, "8.20"));
}

TEST(SpecializedOverrides, ASpecializationIsJudgedWhereverItIsNamed) {
  ElabFixture f;
  ElaborateSrc(R"(package p;
  class base_t;
    virtual function void f(int a);
    endfunction
  endclass
  class over_t #(type Y = int) extends base_t;
    virtual function void f(Y a);
    endfunction
    static function void g();
    endfunction
  endclass
  over_t #(int) like_in_p;
  over_t #(logic) unlike_in_p;
endpackage
import p::*;
typedef over_t #(int) like_t;
typedef over_t #(byte) unlike_t;
class holder_t;
  over_t #(int) like;
  over_t #(shortint) unlike;
endclass
class under_like_t extends over_t #(int);
endclass
class under_unlike_t extends over_t #(longint);
endclass
module t;
  like_t like;
  over_t #(int) also_like;
  over_t #(bit) unlike;
  initial begin
    static over_t #(int) like_here = null;
    static over_t #(real) unlike_here = null;
    over_t #(int)::g();
    over_t #(time)::g();
  end
endmodule
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 7U);
  for (const uint32_t kLine : {13U, 17U, 20U, 24U, 29U, 32U, 34U}) {
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(),
                      "virtual method override argument 'a' of 'over_t::f' has "
                      "mismatched type in this specialization",
                      kLine, "8.20"))
        << kLine;
  }
}

TEST(SpecializedOverrides, AReturnTypeIsJudgedInEachSpecialization) {
  ElabFixture f;
  ElaborateSrc(R"(class k_t;
endclass
class d_t extends k_t;
endclass
class o_t;
endclass
class base_t;
  virtual function int f();
  endfunction
  virtual function k_t g();
  endfunction
endclass
class number_t #(type Y = int) extends base_t;
  virtual function Y f();
  endfunction
endclass
class handle_t #(type Y = k_t) extends base_t;
  virtual function Y g();
  endfunction
endclass
module t;
  number_t #(int) a;
  number_t #(logic) b;
  handle_t #(k_t) c;
  handle_t #(d_t) d;
  handle_t #(o_t) e;
endmodule
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 2U);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "virtual method override 'number_t::f' has "
                            "mismatched return type in this specialization",
                            23, "8.20"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "virtual method override 'handle_t::g' has "
                            "mismatched return type in this specialization",
                            26, "8.20"));
}

TEST(SpecializedOverrides,
     AnArgumentThatIsAParameterAroundItIsJudgedForEachOfItsTypes) {
  ElabFixture f;
  ElaborateSrc(R"(class base_t;
  virtual function void f(int a);
  endfunction
endclass
class over_t #(type Y = int) extends base_t;
  virtual function void f(Y a);
  endfunction
endclass
class like_t #(type T = int); over_t #(T) p; endclass like_t #(int) a;
class unlike_t #(type T = int); over_t #(T) p; endclass unlike_t #(logic) b;
module like_m #(type T = int) (); over_t #(T) v; endmodule module t; like_m #(int) c(); endmodule
module unlike_m #(type T = int) (); over_t #(T) v; endmodule module u; t below(); unlike_m #(logic) d(); endmodule
)",
               f, "u");
  EXPECT_EQ(f.diag.ErrorCount(), 2U);
  for (const uint32_t kLine : {10U, 12U}) {
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(),
                      "virtual method override argument 'a' of 'over_t::f' has "
                      "mismatched type in this specialization",
                      kLine, "8.20"))
        << kLine;
  }
}

TEST(SpecializedOverrides, AnotherPackagesClassOfTheNameIsAnotherType) {
  ElabFixture f;
  ElaborateSrc(R"(package p;
  class k_t;
  endclass
  class base_t;
    virtual function void f(k_t x);
    endfunction
  endclass
endpackage
package q;
  class k_t;
  endclass
endpackage
class over_t #(type Y = p::k_t) extends p::base_t;
  virtual function void f(Y x);
  endfunction
endclass
module t;
  over_t #(p::k_t) a;
  over_t #() b;
  over_t #(q::k_t) c;
endmodule
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "virtual method override argument 'x' of 'over_t::f' has "
                    "mismatched type in this specialization",
                    20, "8.20"));
}

TEST(SpecializedOverrides,
     DISABLED_AnotherSpecializationOfTheClassIsAnotherType) {
  ElabFixture f;
  ElaborateSrc(R"(package p;
  class k_t #(type T = int, int N = 1);
  endclass
  class base_t;
    virtual function void f(k_t #(int, 2) x);
    endfunction
    virtual function k_t #(int) g();
    endfunction
  endclass
endpackage
package q;
  class like_t extends p::base_t;
    virtual function void f(p::k_t #(int, 2) x);
    endfunction
    virtual function p::k_t #() g();
    endfunction
  endclass
  class other_type_t extends p::base_t;
    virtual function void f(p::k_t #(logic, 2) x);
    endfunction
    virtual function p::k_t #(logic) g();
    endfunction
  endclass
  class other_value_t extends p::base_t;
    virtual function void f(p::k_t #(int, 3) x);
    endfunction
    virtual function p::k_t #(int, 2) g();
    endfunction
  endclass
endpackage
module t;
endmodule
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 4U);
  for (const uint32_t kLine : {19U, 25U}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "virtual method override argument 'x' has mismatched type", kLine,
        "8.20"))
        << kLine;
  }
  for (const uint32_t kLine : {21U, 27U}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "virtual method override has mismatched return type", kLine, "8.20"))
        << kLine;
  }
}

TEST(SpecializedOverrides, APrefixAndATypedefdBaseAreJudged) {
  ElabFixture f;
  ElaborateSrc(R"(class base_t;
  virtual function void f(int a);
  endfunction
endclass
class over_t #(type Y = int) extends base_t;
  typedef byte count_t;
  virtual function void f(Y a);
  endfunction
endclass
typedef over_t #(int) like_t;
class under_like_t extends like_t;
  virtual function void f(int a);
  endfunction
endclass
class under_unlike_t extends like_t;
  virtual function void f(logic a);
  endfunction
endclass
module t;
  over_t #(int)::count_t like;
  over_t #(logic)::count_t unlike;
endmodule
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 2U);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "virtual method override argument 'a' has mismatched type", 16, "8.20"));
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "virtual method override argument 'a' of 'over_t::f' has "
                    "mismatched type in this specialization",
                    21, "8.20"));
}

TEST(SpecializedOverrides, AnInterfaceClassMayComeFromTheOneReturned) {
  ElabFixture f;
  ElaborateSrc(R"(interface class i_t;
endclass
interface class left_t extends i_t;
endclass
interface class right_t extends i_t;
endclass
interface class both_t extends left_t, right_t;
endclass
interface class o_t;
endclass
interface class under_o_t extends o_t;
endclass
class base_t;
  virtual function i_t g();
  endfunction
endclass
class over_t #(type Y = i_t) extends base_t;
  virtual function Y g();
  endfunction
endclass
module t;
  over_t #(i_t) a;
  over_t #(left_t) b;
  over_t #(both_t) c;
  over_t #(under_o_t) d;
  over_t #(int) e;
endmodule
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 2U);
  for (const uint32_t kLine : {25U, 26U}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "virtual method override 'over_t::g' has "
                              "mismatched return type in this specialization",
                              kLine, "8.20"))
        << kLine;
  }
}

TEST(SpecializedOverrides, APrefixBeforeANameThroughAnotherClassIsJudged) {
  ElabFixture f;
  ElaborateSrc(R"(class base_t;
  virtual function void f(int a);
  endfunction
endclass
class plain_t #(type Y = int);
  typedef byte count_t;
endclass
class over_t #(type Z = int) extends base_t;
  typedef plain_t #(int)::count_t near_t;
  virtual function void f(Z a);
  endfunction
endclass
module t;
  over_t #(int)::near_t like;
  over_t #(logic)::near_t unlike;
endmodule
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "virtual method override argument 'a' of 'over_t::f' has "
                    "mismatched type in this specialization",
                    15, "8.20"));
}

TEST(SpecializedOverrides, AReturnTypeDerivedThroughAnArgumentIsJudgedByIt) {
  ElabFixture f;
  ElaborateSrc(R"(class a_t;
endclass
class b_t;
endclass
class e_t #(type P = a_t) extends P;
endclass
class over_a_t extends e_t #(a_t);
endclass
class over_b_t extends e_t #(b_t);
endclass
class base_t;
  virtual function a_t g();
  endfunction
endclass
class like_t extends base_t;
  virtual function over_a_t g();
  endfunction
endclass
class unlike_t extends base_t;
  virtual function over_b_t g();
  endfunction
endclass
class straight_like_t extends base_t;
  virtual function e_t #(a_t) g();
  endfunction
endclass
class straight_unlike_t extends base_t;
  virtual function e_t #(b_t) g();
  endfunction
endclass
module t;
endmodule
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 2U);
  for (const uint32_t kLine : {20U, 28U}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "virtual method override has mismatched return type", kLine, "8.20"))
        << kLine;
  }
}

}  // namespace
