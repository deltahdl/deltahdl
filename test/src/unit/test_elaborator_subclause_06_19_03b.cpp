#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_elab_no_error.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(Elaboration, EnumArrayLocatorResultAssignedToEnumQueueAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef enum {A, B} e_t;\n"
      "  e_t ea[2];\n"
      "  e_t eq[$];\n"
      "  initial begin\n"
      "    eq = ea.min;\n"
      "    eq = ea.max();\n"
      "    eq = ea.unique;\n"
      "    eq = ea.find with (item == A);\n"
      "    eq = ea.find_first with (item == B);\n"
      "    eq = ea.find_last(x) with (x != A);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(Elaboration, IntQueueFromLocatorAssignedToEnumQueueIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef enum {A, B} e_t;\n"
      "  e_t ea[2];\n"
      "  int ia[2];\n"
      "  e_t eq[$];\n"
      "  initial begin\n"
      "    eq = ia.min;\n"
      "    eq = ea.find_index with (item == A);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "integer assigned to enum variable without cast", 7,
                            "6.19.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "integer assigned to enum variable without cast", 8,
                            "6.19.3"));
}

TEST(Elaboration, EnumKeyedIndexLocatorResultAssignedToEnumQueue) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef enum {A, B} e_t;\n"
      "  int aa[e_t];\n"
      "  int ka[int];\n"
      "  e_t eq[$];\n"
      "  initial begin\n"
      "    int la[e_t];\n"
      "    eq = aa.find_index with (item > 0);\n"
      "    eq = la.unique_index;\n"
      "    eq = ka.find_first_index with (item > 0);\n"
      "    eq = aa.min;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "integer assigned to enum variable without cast",
                            10, "6.19.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "integer assigned to enum variable without cast",
                            11, "6.19.3"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "integer assigned to enum variable without cast",
                             8, "6.19.3"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "integer assigned to enum variable without cast",
                             9, "6.19.3"));
}

struct EnumAssignPlace {
  const char* src;
  const char* at;
  const char* cast_from;
  const char* cast_to;
};

constexpr EnumAssignPlace kIntegerToEnumPlaces[] = {
    {"typedef enum {A, B} e_t;\n"
     "class K;\n"
     "  e_t v;\n"
     "  function void f(); v = 1; endfunction\n"
     "endclass\n",
     "v = 1", "v = 1", "v = e_t'(1)"},
    {"package p;\n"
     "  typedef enum {A, B} e_t;\n"
     "  e_t v = 1;\n"
     "endpackage\n",
     "v = 1", "v = 1", "v = e_t'(1)"},
    {"typedef enum {A, B} e_t;\n"
     "e_t v = 1;\n",
     "v = 1", "v = 1", "v = e_t'(1)"},
    {"typedef enum {A, B} e_t;\n"
     "interface ifc;\n"
     "  e_t v;\n"
     "  initial v = 1;\n"
     "endinterface\n",
     "v = 1", "v = 1", "v = e_t'(1)"},
    {"typedef enum {A, B} e_t;\n"
     "checker ck;\n"
     "  e_t v = 1;\n"
     "endchecker\n",
     "v = 1", "v = 1", "v = e_t'(1)"},
    {"typedef enum {A, B} e_t;\n"
     "module t;\n"
     "  if (1) begin : g\n"
     "    e_t v;\n"
     "    initial v = 1;\n"
     "  end\n"
     "endmodule\n",
     "v = 1", "v = 1", "v = e_t'(1)"},
    {"typedef enum {A, B} e_t;\n"
     "module t;\n"
     "  e_t v;\n"
     "  assign v = 1;\n"
     "endmodule\n",
     "v = 1", "v = 1", "v = e_t'(1)"},
    {"typedef enum {A, B} e_t;\n"
     "module t;\n"
     "  e_t v;\n"
     "  task automatic tk(output int o); o = 1; endtask\n"
     "  initial tk(v);\n"
     "endmodule\n",
     "tk(v)", "output int o); o = 1", "output e_t o); o = B"},
    {"typedef enum {A, B} e_t;\n"
     "module t;\n"
     "  function automatic void f(e_t a = 1); endfunction\n"
     "endmodule\n",
     "a = 1", "a = 1", "a = e_t'(1)"},
    {"typedef enum {A, B} e_t;\n"
     "typedef struct {e_t e; int n;} s_t;\n"
     "module t;\n"
     "  s_t s;\n"
     "  initial s.e = 1;\n"
     "endmodule\n",
     "s.e = 1", "s.e = 1", "s.e = e_t'(1)"},
    {"typedef enum {A, B} e_t;\n"
     "module t;\n"
     "  e_t arr [2];\n"
     "  initial arr[0] = 1;\n"
     "endmodule\n",
     "arr[0] = 1", "arr[0] = 1", "arr[0] = B"},
};

TEST(Elaboration, DISABLED_IntegerAssignedToAnEnumIsReportedInEveryPlace) {
  for (const auto& place : kIntegerToEnumPlaces) {
    SCOPED_TRACE(place.src);
    ElabFixture f;
    ElaborateSrc(place.src, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "without cast",
                              LineHolding(place.src, place.at), "6.19.3"));
  }
}

TEST(Elaboration, CastToTheEnumTypeIsAcceptedInEveryPlace) {
  for (const auto& place : kIntegerToEnumPlaces) {
    std::string src = place.src;
    std::string_view from = place.cast_from;
    src.replace(src.find(from), from.size(), place.cast_to);
    SCOPED_TRACE(src);
    ElabFixture f;
    ElaborateSrc(src, f);
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(Elaboration, AConstructorOrAPlainCallAssignedToAnEnumIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef enum {A, B} e_t;\n"
      "  e_t ev;\n"
      "  function int f(); return 1; endfunction\n"
      "  initial begin\n"
      "    ev = new;\n"
      "    ev = f();\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'new' is assigned to 'ev', which is neither a "
                            "dynamic array nor a class handle",
                            6, "7.5.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "integer assigned to enum variable without cast", 7,
                            "6.19.3"));
}

TEST(Elaboration, AParameterOfAPackagesClassAssignedToAnEnumIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n"
      "  class C;\n"
      "    localparam int K = 1;\n"
      "  endclass\n"
      "endpackage\n"
      "module m;\n"
      "  typedef enum {A, B} e_t;\n"
      "  e_t ev;\n"
      "  initial ev = p::C::K;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "integer assigned to enum variable without cast", 9,
                            "6.19.3"));
}

TEST(Elaboration, AStringAssignedToAnEnumIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  typedef enum {A, B} e_t;\n"
      "  string s;\n"
      "  e_t v;\n"
      "  initial v = s;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "value of non-enum variable 's' assigned to enum "
                            "variable without cast",
                            5, "6.19.3"));
}

TEST(Elaboration, AnEnumNetIsAssignedToAVariableOfItsOwnType) {
  ExpectNoError(
      "module t;\n"
      "  wire enum logic [1:0] {A, B} w;\n"
      "  var type(w) v;\n"
      "  initial v = w;\n"
      "endmodule\n");
}

TEST(Elaboration, AnEnumArgumentLeftToItsDefaultIsAccepted) {
  ExpectNoError(
      "module t;\n"
      "  typedef enum {A, B} e_t;\n"
      "  function automatic int g(e_t p = B, int q = 0);\n"
      "    return q;\n"
      "  endfunction\n"
      "  int y;\n"
      "  initial y = g(, 1);\n"
      "endmodule\n");
}

TEST(Elaboration, AProductionInAnEnumFunctionReturnsItsOwnType) {
  ExpectNoError(
      "module t;\n"
      "  typedef enum {A, B} e_t;\n"
      "  function automatic e_t g();\n"
      "    randsequence(main)\n"
      "      void main : num { return; };\n"
      "      int num : { return 7; };\n"
      "    endsequence\n"
      "    return B;\n"
      "  endfunction\n"
      "endmodule\n");
}

TEST(IntegerOfAnotherInstance, DISABLED_ItIsReportedForAnEnumeration) {
  ElabFixture f;
  ElaborateSrc(R"(module m;
  typedef enum {A, B} e_t;
  e_t e;
  int i;
endmodule
module t;
  m u(), v();
  initial begin
    u.e = v.i;
    u.i = v.e;
  end
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "value of non-enum variable 'v.i' assigned to enum variable without cast",
      9, "6.19.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
