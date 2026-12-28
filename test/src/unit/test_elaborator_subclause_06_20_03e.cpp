#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

namespace {

struct Rejected {
  std::string source;
  std::string message;
  std::vector<std::uint32_t> lines;
  std::string subclause;
};

void ExpectReportedAsWritten(const std::vector<Rejected>& designs) {
  for (const Rejected& design : designs) {
    ElabFixture f;
    ElaborateSrc(design.source, f);
    for (const std::uint32_t kLine : design.lines) {
      EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), design.message, kLine,
                                design.subclause))
          << design.source;
    }
    EXPECT_EQ(f.diag.ErrorCount(), design.lines.size()) << design.source;
  }
}

TEST(TypeParameterNamedInAReport, RestrictedParameterGivenAnotherKindOfType) {
  ExpectReportedAsWritten({
      {.source = "typedef int T;\n"
                 "class K;\n"
                 "  typedef byte inner;\n"
                 "endclass\n"
                 "interface class I;\n"
                 "endclass\n"
                 "class C #(type class T = K);\n"
                 "endclass\n"
                 "module top;\n"
                 "  C #(T) c;\n"
                 "endmodule\n",
       .message = "type parameter 'T' is restricted to a class type but is "
                  "assigned a type that is not a class",
       .lines = {10},
       .subclause = "6.20.3"},
      {.source = "typedef int T;\n"
                 "class K;\n"
                 "  typedef byte inner;\n"
                 "endclass\n"
                 "interface class I;\n"
                 "endclass\n"
                 "class C #(type class T = K);\n"
                 "endclass\n"
                 "module top;\n"
                 "  C #(I) c;\n"
                 "endmodule\n",
       .message = "type parameter 'T' is restricted to a class type but is "
                  "assigned 'I', which is an interface class",
       .lines = {10},
       .subclause = "6.20.3"},
      {.source = "typedef int T;\n"
                 "class K;\n"
                 "  typedef byte inner;\n"
                 "endclass\n"
                 "interface class I;\n"
                 "endclass\n"
                 "class C #(type interface class T = I);\n"
                 "endclass\n"
                 "module top;\n"
                 "  C #(K) c;\n"
                 "endmodule\n",
       .message = "type parameter 'T' is restricted to an interface class type "
                  "but is assigned 'K', which is an ordinary class",
       .lines = {10},
       .subclause = "6.20.3"},
      {.source = "typedef int T;\n"
                 "class K;\n"
                 "  typedef byte inner;\n"
                 "endclass\n"
                 "interface class I;\n"
                 "endclass\n"
                 "class C #(type enum T);\n"
                 "endclass\n"
                 "module top;\n"
                 "  C #(T) c;\n"
                 "endmodule\n",
       .message = "type parameter 'T' is assigned a type that does not conform "
                  "to the required enum kind",
       .lines = {10},
       .subclause = "6.20.3"},
  });
}

TEST(TypeParameterNamedInAReport, ParameterGivenNoType) {
  ExpectReportedAsWritten({
      {.source = "typedef int T;\n"
                 "class K;\n"
                 "  typedef byte inner;\n"
                 "endclass\n"
                 "interface class I;\n"
                 "endclass\n"
                 "class C #(type T = int);\n"
                 "endclass\n"
                 "module top;\n"
                 "  C #(3 + 4) c;\n"
                 "endmodule\n",
       .message = "parameter value assignment for type parameter 'T' of 'C' "
                  "does not name a type",
       .lines = {10},
       .subclause = "6.20.3"},
      {.source = "typedef int T;\n"
                 "class K;\n"
                 "  typedef byte inner;\n"
                 "endclass\n"
                 "interface class I;\n"
                 "endclass\n"
                 "class C #(type T = int);\n"
                 "endclass\n"
                 "module top;\n"
                 "  int v;\n"
                 "  C #(v) c;\n"
                 "endmodule\n",
       .message = "parameter value assignment for type parameter 'T' of 'C' "
                  "does not name a type",
       .lines = {11},
       .subclause = "6.20.3"},
  });
}

TEST(TypeParameterNamedInAReport, ParameterLeftWithoutAValueOrGivenTwo) {
  ExpectReportedAsWritten({
      {.source = "typedef int T;\n"
                 "class K;\n"
                 "  typedef byte inner;\n"
                 "endclass\n"
                 "interface class I;\n"
                 "endclass\n"
                 "class C #(type T);\n"
                 "endclass\n"
                 "module top;\n"
                 "  C c;\n"
                 "endmodule\n",
       .message = "parameter 'T' has no default value",
       .lines = {10},
       .subclause = "8.25"},
      {.source = "typedef int T;\n"
                 "class K;\n"
                 "  typedef byte inner;\n"
                 "endclass\n"
                 "interface class I;\n"
                 "endclass\n"
                 "class C #(type S = int, type T);\n"
                 "endclass\n"
                 "module top;\n"
                 "  C #(.S(int)) c;\n"
                 "endmodule\n",
       .message = "gives no value to parameter 'T', which has no default value",
       .lines = {10},
       .subclause = "8.25"},
      {.source = "typedef int T;\n"
                 "class K;\n"
                 "  typedef byte inner;\n"
                 "endclass\n"
                 "interface class I;\n"
                 "endclass\n"
                 "class C #(type T = int);\n"
                 "endclass\n"
                 "module top;\n"
                 "  C #(.T(int), .T(byte)) c;\n"
                 "endmodule\n",
       .message = "parameter 'T' of class 'C' is assigned more than once",
       .lines = {10},
       .subclause = "23.10.2.2"},
      {.source = "typedef int T;\n"
                 "class K;\n"
                 "  typedef byte inner;\n"
                 "endclass\n"
                 "interface class I;\n"
                 "endclass\n"
                 "class C #(int N = 1, localparam type T = logic);\n"
                 "endclass\n"
                 "module top;\n"
                 "  C #(.T(int)) c;\n"
                 "endmodule\n",
       .message = "class 'C' has no parameter 'T'",
       .lines = {10},
       .subclause = "23.10.2.2"},
  });
}

TEST(TypeParameterNamedInAReport,
     ParameterImplementedOrExtendedByAnInterfaceClass) {
  ExpectReportedAsWritten({
      {.source = "typedef int T;\n"
                 "class K;\n"
                 "  typedef byte inner;\n"
                 "endclass\n"
                 "interface class I;\n"
                 "endclass\n"
                 "class C #(type T = I) implements T;\n"
                 "endclass\n"
                 "module top;\n"
                 "endmodule\n",
       .message = "class 'C' names type parameter 'T' where only an interface "
                  "class can be implemented",
       .lines = {7},
       .subclause = "8.26.4"},
      {.source = "typedef int T;\n"
                 "class K;\n"
                 "  typedef byte inner;\n"
                 "endclass\n"
                 "interface class I;\n"
                 "endclass\n"
                 "interface class C #(type T = I) extends T;\n"
                 "endclass\n"
                 "module top;\n"
                 "endmodule\n",
       .message = "interface class 'C' names type parameter 'T' where only an "
                  "interface class can be extended",
       .lines = {7},
       .subclause = "8.26.4"},
  });
}

TEST(TypeParameterNamedInAReport, PrefixInAPlaceThatTakesNone) {
  ExpectReportedAsWritten({
      {.source = "typedef int T;\n"
                 "class K;\n"
                 "  typedef byte inner;\n"
                 "endclass\n"
                 "interface class I;\n"
                 "endclass\n"
                 "class C #(type T = K);\n"
                 "  T::inner v;\n"
                 "endclass\n"
                 "module top;\n"
                 "endmodule\n",
       .message = "type parameter 'T' may prefix the class scope resolution "
                  "operator only within",
       .lines = {8},
       .subclause = "6.20.3"},
  });
}

TEST(TypeParameterNamedInAReport, PrefixThatIsNoClass) {
  ExpectReportedAsWritten({
      {.source = "typedef int T;\n"
                 "class K;\n"
                 "  typedef byte inner;\n"
                 "endclass\n"
                 "interface class I;\n"
                 "endclass\n"
                 "class C #(type T = K); typedef T::inner w; endclass module "
                 "top; C #(int) c; endmodule\n",
       .message = "type parameter 'T' used as a class scope resolution prefix "
                  "does not resolve to a class",
       .lines = {7},
       .subclause = "6.20.3"},
      {.source = "class K;\n"
                 "  typedef byte inner;\n"
                 "endclass\n"
                 "class X #(type V = int);\n"
                 "endclass\n"
                 "module other;\n"
                 "  typedef int T;\n"
                 "endmodule\n"
                 "module top #(type T = int);\n"
                 "  X #(T::inner) v;\n"
                 "  var type(X #(T::inner)) w;\n"
                 "endmodule\n",
       .message = "type parameter 'T' used as a class scope resolution prefix "
                  "does not resolve to a class",
       .lines = {10, 11},
       .subclause = "6.20.3"},
      {.source = "class K;\n"
                 "  typedef byte inner;\n"
                 "endclass\n"
                 "class X #(type V = int);\n"
                 "endclass\n"
                 "module other;\n"
                 "  typedef int T;\n"
                 "endmodule\n"
                 "localparam type T = int;\n"
                 "X #(T::inner) v;\n"
                 "var type(X #(T::inner)) w;\n"
                 "module top;\n"
                 "endmodule\n",
       .message = "type parameter 'T' used as a class scope resolution prefix "
                  "does not resolve to a class",
       .lines = {10, 11},
       .subclause = "6.20.3"},
      {.source = "package q;\n"
                 "  class X #(type V = int);\n"
                 "  endclass\n"
                 "  typedef int A;\n"
                 "  typedef int B;\n"
                 "  localparam type T = int;\n"
                 "  X #(T::inner) v;\n"
                 "  var type(X #(T::inner)) w;\n"
                 "endpackage\n"
                 "module other;\n"
                 "  typedef int T;\n"
                 "endmodule\n"
                 "module top;\n"
                 "endmodule\n",
       .message = "type parameter 'T' used as a class scope resolution prefix "
                  "does not resolve to a class",
       .lines = {7, 8},
       .subclause = "6.20.3"},
  });
}

TEST(TypeParameterNamedInAReport, PrefixThatIsAClassIsAccepted) {
  EXPECT_TRUE(
      ElabOk("typedef int T;\n"
             "class K;\n"
             "  typedef byte inner;\n"
             "endclass\n"
             "interface class I;\n"
             "endclass\n"
             "class C #(type T = K);\n"
             "  typedef T::inner w;\n"
             "endclass\n"
             "module top;\n"
             "  C #(K) c;\n"
             "endmodule\n"));
}

}  // namespace
