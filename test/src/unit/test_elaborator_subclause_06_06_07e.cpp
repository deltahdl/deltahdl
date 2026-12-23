#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string Typedefs() {
  return "  typedef logic [3:0] V;\n"
         "  typedef struct { int a; } T;\n"
         "  typedef struct { int a; } U;\n";
}

std::string Function(const std::string& return_type,
                     const std::string& argument) {
  return "  function automatic " + return_type + " res(input " + argument +
         ");\n"
         "    res = d[0];\n"
         "  endfunction\n";
}

struct Place {
  const char* name;
  std::string open;
  std::string close;
};

std::vector<Place> NettypePlaces() {
  return {
      {"module", "module m;\n", "endmodule\n"},
      {"package", "package pk;\n", "endpackage\nmodule m;\nendmodule\n"},
      {"compilation unit", "", "module m;\nendmodule\n"},
  };
}

std::string Source(const Place& place, const std::string& nettype_type,
                   const std::string& function) {
  return place.open + Typedefs() + function + "  nettype " + nettype_type +
         " nt with res;\n" + place.close;
}

struct Pairing {
  const char* nettype_type;
  const char* written_type;
};

constexpr Pairing kMatching[] = {
    {"logic [3:0]", "logic [3:0]"}, {"real", "real"}, {"V", "logic [3:0]"},
    {"logic [3:0]", "V"},           {"V", "V"},       {"T", "T"},
};

constexpr Pairing kDiffering[] = {
    {"logic [3:0]", "logic [7:0]"}, {"logic [3:0]", "logic signed [3:0]"},
    {"logic [3:0]", "bit [3:0]"},   {"real", "shortreal"},
    {"V", "logic [7:0]"},           {"T", "U"},
};

std::string NettypeTypeWording(const char* nettype_type, const char* before) {
  const std::string kType = nettype_type;
  if (kType == "V" || kType == "T")
    return std::string(before) + "'" + kType + "'";
  return "the nettype's data type";
}

TEST(NettypeResolutionTypes, MatchingReturnAndElementTypesAreAccepted) {
  for (const Place& place : NettypePlaces()) {
    for (const Pairing& pairing : kMatching) {
      SCOPED_TRACE(std::string(place.name) + ": " + pairing.nettype_type +
                   " and " + pairing.written_type);
      ElabFixture f;
      Elaborate(Source(place, pairing.nettype_type,
                       Function(pairing.written_type,
                                std::string(pairing.written_type) + " d[]")),
                f);
      EXPECT_FALSE(f.has_errors);
    }
  }
}

TEST(NettypeResolutionTypes, ADifferingReturnTypeIsReported) {
  for (const Place& place : NettypePlaces()) {
    for (const Pairing& pairing : kDiffering) {
      SCOPED_TRACE(std::string(place.name) + ": " + pairing.nettype_type +
                   " and " + pairing.written_type);
      const std::string kSrc =
          Source(place, pairing.nettype_type,
                 Function(pairing.written_type,
                          std::string(pairing.nettype_type) + " d[]"));
      ElabFixture f;
      Elaborate(kSrc, f);
      EXPECT_TRUE(ReportedError(
          f.diag.Diagnostics(),
          "resolution function 'res' of user-defined nettype 'nt' shall have "
          "a return type of " +
              NettypeTypeWording(pairing.nettype_type, ""),
          LineHolding(kSrc, "nettype"), "6.6.7"));
    }
  }
}

TEST(NettypeResolutionTypes, ADifferingArgumentElementTypeIsReported) {
  for (const Place& place : NettypePlaces()) {
    for (const Pairing& pairing : kDiffering) {
      SCOPED_TRACE(std::string(place.name) + ": " + pairing.nettype_type +
                   " and " + pairing.written_type);
      const std::string kSrc =
          Source(place, pairing.nettype_type,
                 "  function automatic " + std::string(pairing.nettype_type) +
                     " res(input " + pairing.written_type +
                     " d[]);\n"
                     "    " +
                     pairing.nettype_type +
                     " r;\n"
                     "    return r;\n"
                     "  endfunction\n");
      ElabFixture f;
      Elaborate(kSrc, f);
      EXPECT_TRUE(ReportedError(
          f.diag.Diagnostics(),
          "resolution function 'res' of user-defined nettype 'nt' needs a "
          "dynamic array argument whose elements are of " +
              NettypeTypeWording(pairing.nettype_type, "type "),
          LineHolding(kSrc, "nettype"), "6.6.7"));
    }
  }
}

TEST(NettypeResolutionTypes, AnArgumentOfAnyKindButADynamicArrayIsReported) {
  const std::vector<std::string> kArguments = {
      "logic [3:0] d", "logic [3:0] d[$]", "logic [3:0] d[int]",
      "logic [3:0] d[2]"};
  for (const std::string& argument : kArguments) {
    SCOPED_TRACE(argument);
    const std::string kSrc =
        "module m;\n"
        "  function automatic logic [3:0] res(input " +
        argument +
        ");\n"
        "    return 4'h0;\n"
        "  endfunction\n"
        "  nettype logic [3:0] nt with res;\n"
        "endmodule\n";
    ElabFixture f;
    Elaborate(kSrc, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "resolution function 'res' of user-defined "
                              "nettype 'nt' shall take an argument whose type "
                              "is a dynamic array",
                              5, "6.6.7"));
  }
}

TEST(NettypeResolutionTypes, APackagesTypedefIsJudgedAsItsType) {
  const std::string kQ = "package q;\n  typedef logic [3:0] T;\nendpackage\n";
  const std::string kPk = "package pk;\n  typedef logic [3:0] T;\nendpackage\n";
  const std::vector<std::string> kAccepted = {
      kQ + "package pk;\n  nettype logic [3:0] plain;\n" +
          Function("q::T", "q::T d[]") +
          "  nettype q::T nt with res;\nendpackage\nmodule m;\nendmodule\n",
      kPk + "module m;\n  import pk::*;\n" + Function("T", "T d[]") +
          "  nettype T nt with res;\nendmodule\n",
      kPk + "module m;\n  import pk::*;\n" +
          Function("logic [3:0]", "logic [3:0] d[]") +
          "  nettype T nt with res;\nendmodule\n",
  };
  for (const std::string& src : kAccepted) {
    SCOPED_TRACE(src);
    ElabFixture f;
    Elaborate(src, f);
    EXPECT_FALSE(f.has_errors);
  }
  const std::string kSrc = kPk + "module m;\n  import pk::*;\n" +
                           Function("logic [7:0]", "T d[]") +
                           "  nettype T nt with res;\nendmodule\n";
  ElabFixture f;
  Elaborate(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "resolution function 'res' of user-defined "
                            "nettype 'nt' shall have a return type of 'T'",
                            LineHolding(kSrc, "nettype"), "6.6.7"));
}

std::string ClassMethod(const std::string& typedefs,
                        const std::string& written) {
  return "class C;\n" + typedefs + "  static function " + written +
         " res(input " + written +
         " d[]);\n"
         "    return d[0];\n"
         "  endfunction\n"
         "endclass\n";
}

TEST(NettypeResolutionTypes, AClassMethodsTypesAreSeenFromItsClass) {
  const std::string kClassTypedefs =
      "  typedef logic [7:0] Other;\n  typedef logic [3:0] V;\n";
  const std::string kNettype =
      "module m;\n  nettype logic [3:0] nt with C::res;\nendmodule\n";
  const std::vector<std::string> kAccepted = {
      ClassMethod(kClassTypedefs, "V") + kNettype,
      "typedef logic [3:0] W;\n" + ClassMethod("", "W") + kNettype,
      "package pk;\n  typedef logic [3:0] T;\nendpackage\n" +
          ClassMethod("  typedef logic [7:0] T;\n", "pk::T") + kNettype,
  };
  for (const std::string& src : kAccepted) {
    SCOPED_TRACE(src);
    ElabFixture f;
    Elaborate(src, f);
    EXPECT_FALSE(f.has_errors);
  }
  const std::string kSrc =
      ClassMethod("  typedef logic [3:0] Other;\n  typedef logic [7:0] V;\n",
                  "V") +
      kNettype;
  ElabFixture f;
  Elaborate(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "resolution function 'res' of user-defined "
                            "nettype 'nt' shall have a return type of the "
                            "nettype's data type",
                            LineHolding(kSrc, "nettype"), "6.6.7"));
}

constexpr const char* kBoundScopes[] = {
    "module m #(parameter int N = N0, parameter int M = M0);\nBODYendmodule\n",
    "module m;\n  parameter int N = N0, M = M0;\nBODYendmodule\n",
    "module m;\n  localparam int N = N0, M = M0;\nBODYendmodule\n",
    "interface m;\n  localparam int N = N0, M = M0;\nBODYendinterface\n"
    "module t;\n  m u();\nendmodule\n",
    "module m #(parameter int N = 9, parameter int M = 9);\nBODYendmodule\n"
    "module t;\n  m #(.N(N0), .M(M0)) u();\nendmodule\n",
    "module m #(parameter int N = 8, parameter int M = 9);\nBODYendmodule\n"
    "module t;\n  m #(N0, M0) u();\nendmodule\n",
    "module m #(parameter int N = 8, parameter int M = 9);\nBODYendmodule\n"
    "module t;\n  m u();\n  defparam u.N = N0, u.M = M0;\nendmodule\n",
    "module m #(parameter int N = 9, parameter int M = 9);\nBODYendmodule\n"
    "module t;\n  m u();\n  defparam u.N = N0, u.M = M0;\nendmodule\n",
    "parameter int N = N0, M = M0;\nmodule m;\nBODYendmodule\n",
    "parameter int N = N0, M = M0;\nBODYmodule m;\nendmodule\n",
    "package pk;\n  parameter int N = N0, M = M0;\nendpackage\n"
    "module m;\n  import pk::*;\nBODYendmodule\n",
    "package pk;\n  parameter int N = N0, M = M0;\nBODYendpackage\n"
    "module m;\nendmodule\n"};

constexpr const char* kBoundTypes[] = {
    "  typedef int A [N];\n  typedef int B [M];\n",
    "  typedef int A [N:1];\n  typedef int B [M:1];\n",
    "  typedef int A [4][N];\n  typedef int B [4][M];\n",
    "  typedef logic [N-1:0] A;\n  typedef logic [M-1:0] B;\n",
    "  typedef logic [N-1:0] A [3];\n  typedef logic [M-1:0] B [3];\n"};

void ReplaceAll(std::string& text, const std::string& from,
                const std::string& to) {
  for (auto at = text.find(from); at != std::string::npos;
       at = text.find(from, at + to.size()))
    text.replace(at, from.size(), to);
}

std::string BoundSource(const char* scope, const std::string& body, int n,
                        int m) {
  std::string src = scope;
  ReplaceAll(src, "N0", std::to_string(n));
  ReplaceAll(src, "M0", std::to_string(m));
  ReplaceAll(src, "BODY", body);
  return src;
}

std::string BoundBody(const char* types, const std::string& return_type,
                      const std::string& element_type) {
  return std::string(types) + "  function automatic " + return_type +
         " res(input " + element_type + " d[]);\n    " + return_type +
         " r;\n    return r;\n  endfunction\n  nettype A nt with res;\n";
}

TEST(NettypeResolutionTypes, BoundsThatParametersMakeEqualAreAccepted) {
  for (const char* scope : kBoundScopes) {
    for (const char* types : kBoundTypes) {
      const std::string kSrc =
          BoundSource(scope, BoundBody(types, "B", "B"), 5, 5);
      ElabFixture f;
      Elaborate(kSrc, f);
      EXPECT_FALSE(f.has_errors) << kSrc;
    }
  }
}

TEST(NettypeResolutionTypes, AReturnTypeThatAParameterMakesDifferIsReported) {
  for (const char* scope : kBoundScopes) {
    for (const char* types : kBoundTypes) {
      const std::string kSrc =
          BoundSource(scope, BoundBody(types, "B", "A"), 5, 6);
      ElabFixture f;
      Elaborate(kSrc, f);
      EXPECT_TRUE(ReportedError(
          f.diag.Diagnostics(),
          "resolution function 'res' of user-defined nettype 'nt' shall have "
          "a return type of 'A'",
          LineHolding(kSrc, "nettype"), "6.6.7"))
          << kSrc;
    }
  }
}

TEST(NettypeResolutionTypes, AnElementTypeThatAParameterMakesDifferIsReported) {
  for (const char* scope : kBoundScopes) {
    for (const char* types : kBoundTypes) {
      const std::string kSrc =
          BoundSource(scope, BoundBody(types, "A", "B"), 5, 6);
      ElabFixture f;
      Elaborate(kSrc, f);
      EXPECT_TRUE(ReportedError(
          f.diag.Diagnostics(),
          "resolution function 'res' of user-defined nettype 'nt' needs a "
          "dynamic array argument whose elements are of type 'A'",
          LineHolding(kSrc, "nettype"), "6.6.7"))
          << kSrc;
    }
  }
}

TEST(NettypeResolutionTypes, AParameterizedClassesOwnTypeIsAccepted) {
  EXPECT_TRUE(
      ElabOk("class P #(type U = logic);\n"
             "  static function U res(input U d[]); return d[0]; endfunction\n"
             "endclass\n"
             "module m;\n"
             "  nettype logic a with P #(logic)::res;\n"
             "endmodule\n"));
}

TEST(NettypeResolutionTypes, AClassOrCovergroupOnEitherSideIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class P #(type U = logic);\n"
      "  static function U res(input U d[]); return d[0]; endfunction\n"
      "endclass\n"
      "class C; endclass\n"
      "class Q;\n"
      "  static function C res(input C d[]); return d[0]; endfunction\n"
      "endclass\n"
      "covergroup cg; endgroup\n"
      "module m;\n"
      "  nettype C b with P #(C)::res;\n"
      "  nettype cg c with P #(logic)::res;\n"
      "  nettype logic e with Q::res;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "data type of user-defined nettype 'b' is not a "
                            "legal nettype data type",
                            10, "6.6.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "data type of user-defined nettype 'c' is not a "
                            "legal nettype data type",
                            11, "6.6.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "resolution function 'res' of user-defined "
                            "nettype 'e' shall have a return type of the "
                            "nettype's data type",
                            12, "6.6.7"));
  EXPECT_TRUE(f.has_errors);
}

}  // namespace
