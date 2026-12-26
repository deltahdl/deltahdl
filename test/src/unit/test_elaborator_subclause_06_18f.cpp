#include <gtest/gtest.h>

#include <span>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string NamedThroughSeventyTypedefs(std::string_view end) {
  std::string chain(end);
  chain += " typedef e t0;";
  for (int i = 1; i < 69; ++i) {
    chain += " typedef t";
    chain += std::to_string(i - 1);
    chain += " t";
    chain += std::to_string(i);
    chain += ";";
  }
  chain += " typedef t68 T;\n";
  return chain;
}

struct DistantType {
  std::string_view end;
  std::string_view use;
};

struct RefusedType {
  DistantType type;
  std::string_view message;
  std::string_view clause;
};

void ExpectRefused(std::span<const RefusedType> refused) {
  for (const RefusedType& each : refused) {
    const std::string kSource =
        NamedThroughSeventyTypedefs(each.type.end) + std::string(each.type.use);
    SCOPED_TRACE(kSource);
    ElabFixture f;
    ElaborateSrc(kSource, f);
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(), each.message, 2, each.clause));
    EXPECT_EQ(f.diag.ErrorCount(), 1u);
  }
}

void ExpectAccepted(std::span<const DistantType> accepted) {
  for (const DistantType& each : accepted) {
    const std::string kSource =
        NamedThroughSeventyTypedefs(each.end) + std::string(each.use);
    SCOPED_TRACE(kSource);
    ElabFixture f;
    ElaborateSrc(kSource, f);
    EXPECT_FALSE(f.has_errors);
  }
}

constexpr RefusedType kRefusedNets[] = {
    {{"typedef int e;", "module top; wire T w; endmodule\n"},
     "net data type must be 4-state",
     "6.7.1"},
    {{"class C; endclass typedef C e;", "module top; wire T w; endmodule\n"},
     "net data type must be 4-state",
     "6.7.1"},
    {{"typedef struct {int a;} e;", "module top; wire T w; endmodule\n"},
     "unpacked struct/union net member must be a valid net data type",
     "6.7.1"},
    {{"typedef int e [];", "module top; nettype T n; endmodule\n"},
     "data type of user-defined nettype 'n' is not a legal nettype data type",
     "6.6.7"},
    {{"class C; endclass typedef C e;", "module top; nettype T n; endmodule\n"},
     "data type of user-defined nettype 'n' is not a legal nettype data type",
     "6.6.7"},
};

TEST(TypeBehindManyTypedefs, OneThatNoNetMayHaveIsReported) {
  ExpectRefused(kRefusedNets);
}

TEST(TypeBehindManyTypedefs, OneThatANetMayHaveIsAccepted) {
  constexpr DistantType kAccepted[] = {
      {"typedef logic [4:0] e;", "module top; wire T w; endmodule\n"},
      {"typedef struct {logic a;} e;", "module top; wire T w; endmodule\n"},
      {"typedef int e [2];", "module top; nettype T n; endmodule\n"},
      {"typedef real e;", "module top; nettype T n; endmodule\n"},
  };
  ExpectAccepted(kAccepted);
}

constexpr RefusedType kRefusedInClasses[] = {
    {{"class C; rand real r; rand int a; endclass typedef C e;",
      "module top; T c = new; int ok;"
      " initial ok = c.randomize() with {unique {r, a};}; endmodule\n"},
     "the members of a uniqueness constraint shall be of equivalent types",
     "18.5.4"},
    {{"typedef union {int a; int b;} e;",
      "class D; rand T u; endclass module top; endmodule\n"},
     "unpacked union 'u' takes neither the rand nor the randc qualifier",
     "18.4"},
    {{"typedef struct {int a;} e;",
      "class D; randc T u; endclass module top; endmodule\n"},
     "unpacked structure 'u' can be rand but not randc",
     "18.4"},
};

TEST(TypeBehindManyTypedefs, OneThatNoRandomVariableMayHaveIsReported) {
  ExpectRefused(kRefusedInClasses);
}

TEST(TypeBehindManyTypedefs, OneThatARandomVariableMayHaveIsAccepted) {
  constexpr DistantType kAccepted[] = {
      {"class C; rand int r; rand int a; endclass typedef C e;",
       "module top; T c = new; int ok;"
       " initial ok = c.randomize() with {unique {r, a};}; endmodule\n"},
      {"typedef struct {int a;} e;",
       "class D; rand T u; endclass module top; endmodule\n"},
      {"typedef bit [3:0] e;",
       "class D; randc T u; endclass module top; endmodule\n"},
  };
  ExpectAccepted(kAccepted);
}

constexpr RefusedType kRefusedValues[] = {
    {{"typedef real e;", "module top; int a [T]; endmodule\n"},
     "real or shortreal type shall not be used as an associative array index "
     "type",
     "7.8.5"},
    {{"typedef struct {real r;} e;", "module top; int a [T]; endmodule\n"},
     "real or shortreal type shall not be used as an associative array index "
     "type",
     "7.8.5"},
    {{"typedef struct {int a; int b;} e;",
      "module top; T s; typedef byte b7 [7]; b7 b; initial b = b7'(s);"
      " endmodule\n"},
     "bit-stream cast between fixed-size types of different sizes (64 bits to "
     "56 bits) with an unpacked destination is illegal",
     "6.24.3"},
    {{"typedef struct {int a; int b;} e;",
      "module top; T s; int x; initial x = s + 1; endmodule\n"},
     "an unpacked structure or union is not an operand of this operator",
     "11.3"},
    {{"typedef struct {int a; int b;} e;",
      "module top; T v; initial v = '{b: 6, a: 5, c: 4}; endmodule\n"},
     "'c' is not a member of the struct",
     "10.9.2"},
    {{"typedef enum {A, B} e; typedef enum {X, Y} f;",
      "module top; T v; f w; initial v = w; endmodule\n"},
     "value of enum type 'f' assigned to enum variable of type 'e' without "
     "cast",
     "6.19.3"},
};

TEST(TypeBehindManyTypedefs, OneThatItsUseDoesNotTakeIsReported) {
  ExpectRefused(kRefusedValues);
}

TEST(TypeBehindManyTypedefs, OneThatItsUseTakesIsAccepted) {
  constexpr DistantType kAccepted[] = {
      {"typedef int e;", "module top; int a [T]; endmodule\n"},
      {"typedef struct {int r;} e;", "module top; int a [T]; endmodule\n"},
      {"typedef struct {int a; int b;} e;",
       "module top; T s; typedef byte b8 [8]; b8 b; initial b = b8'(s);"
       " endmodule\n"},
      {"typedef struct packed {int a; int b;} e;",
       "module top; T s; int x; initial x = s + 1; endmodule\n"},
      {"typedef struct {int a; int b;} e;",
       "module top; T v; initial v = '{b: 6, a: 5}; endmodule\n"},
      {"typedef enum {A, B} e;",
       "module top; T v; e w; initial v = w; endmodule\n"},
  };
  ExpectAccepted(kAccepted);
}

constexpr RefusedType kRefusedArguments[] = {
    {{"class C; endclass typedef C e;",
      "module top; import \"DPI-C\" function void f(input T x); endmodule\n"},
     "formal argument 'x' has a class type, which cannot be passed through the "
     "DPI",
     "35.5.4"},
    {{"typedef logic [40:0] e;",
      "module top; import \"DPI-C\" function T f(); endmodule\n"},
     "imported function 'f' has result type 'T', which is not permitted for "
     "DPI; function results are restricted to small values",
     "35.5.5"},
    {{"typedef struct {int a; int b;} e;",
      "module top; let f(T x) = x; int i; int j; initial j = f(i);"
      " endmodule\n"},
     "let actual argument 'i' is not cast compatible with the type of formal "
     "'x'",
     "11.12"},
    {{"class C; endclass typedef C e;",
      "module top; let f(T x) = x; int i; int j; initial j = f(i);"
      " endmodule\n"},
     "let actual argument 'i' is not cast compatible with the type of formal "
     "'x'",
     "11.12"},
    {{"class B; typedef logic [4:0] b; endclass typedef B e;"
      " typedef struct {int a; int b;} s_t;",
      "class D extends T; endclass module top; s_t s; let f(D::b x) = x;"
      " int j; initial j = f(s); endmodule\n"},
     "let actual argument 's' is not cast compatible with the type of formal "
     "'x'",
     "11.12"},
};

TEST(TypeBehindManyTypedefs, OneThatNoArgumentMayHaveIsReported) {
  ExpectRefused(kRefusedArguments);
}

TEST(TypeBehindManyTypedefs, OneThatAnArgumentMayHaveIsAccepted) {
  constexpr DistantType kAccepted[] = {
      {"typedef int e;",
       "module top; import \"DPI-C\" function void f(input T x); endmodule\n"},
      {"typedef logic e;",
       "module top; import \"DPI-C\" function T f(); endmodule\n"},
      {"typedef int e;",
       "module top; let f(T x) = x; int i; int j; initial j = f(i);"
       " endmodule\n"},
      {"class B; typedef logic [4:0] b; endclass typedef B e;",
       "class D extends T; endclass module top; int s; let f(D::b x) = x;"
       " int j; initial j = f(s); endmodule\n"},
  };
  ExpectAccepted(kAccepted);
}

constexpr RefusedType kRefusedByRestrictions[] = {
    {{"typedef int e;",
      "module sub #(type enum K = T); endmodule module top; sub u();"
      " endmodule\n"},
     "type parameter 'K' is assigned a type that does not conform to the "
     "required enum kind",
     "6.20.3"},
    {{"class C; endclass typedef C e;",
      "module sub #(type interface class K = T); endmodule module top;"
      " sub u(); endmodule\n"},
     "type parameter 'K' is restricted to an interface class type but is "
     "assigned 'C', which is an ordinary class",
     "6.20.3"},
};

TEST(TypeBehindManyTypedefs, OneThatARestrictedParameterRefusesIsReported) {
  ExpectRefused(kRefusedByRestrictions);
}

TEST(TypeBehindManyTypedefs, OneThatARestrictedParameterTakesIsAccepted) {
  constexpr DistantType kAccepted[] = {
      {"typedef enum {A, B} e;",
       "module sub #(type enum K = T); endmodule module top; sub u();"
       " endmodule\n"},
      {"interface class C; endclass typedef C e;",
       "module sub #(type interface class K = T); endmodule module top;"
       " sub u(); endmodule\n"},
  };
  ExpectAccepted(kAccepted);
}

TEST(TypeBehindManyTypedefs, ArraysOfItAreAssignedToArraysOfItsEnd) {
  constexpr DistantType kAccepted[] = {
      {"typedef int e;",
       "module top; T a [2]; int b [2]; initial a = b; endmodule\n"},
      {"typedef int e;",
       "module top; int b [2]; task t(T a [2]); endtask initial t(b);"
       " endmodule\n"},
      {"typedef int e [3]; typedef int f [3];",
       "module top; T a [2]; f c [2]; initial a = c; endmodule\n"},
  };
  ExpectAccepted(kAccepted);
}

TEST(TypeBehindManyTypedefs, TwoVariablesTypedByEachOtherEndTheSearch) {
  const std::string kSource =
      "module top;\n"
      "  var type(b) a;\n"
      "  var type(a) b;\n"
      "  initial a.q = {a.q, 1};\n"
      "endmodule\n";
  ElabFixture f;
  ElaborateSrc(kSource, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'b' is used before its declaration",
                            LineHolding(kSource, "var type(b) a;"), "6.5"));
}

}  // namespace
