#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

const std::string kTypedefs =
    "  typedef logic [3:0] V;\n"
    "  typedef struct { int a; } T;\n"
    "  typedef struct { int a; } U;\n";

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
  return place.open + kTypedefs + function + "  nettype " + nettype_type +
         " nt with res;\n" + place.close;
}

struct Pairing {
  const char* nettype_type;
  const char* written_type;
};

const std::vector<Pairing> kMatching = {
    {"logic [3:0]", "logic [3:0]"}, {"real", "real"}, {"V", "logic [3:0]"},
    {"logic [3:0]", "V"},           {"V", "V"},       {"T", "T"},
};

const std::vector<Pairing> kDiffering = {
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

}  // namespace
