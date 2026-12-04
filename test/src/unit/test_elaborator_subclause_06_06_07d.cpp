#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <vector>

#include "common/diagnostic.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string Res(const std::string& header = "function automatic",
                const std::string& name = "res") {
  return "  " + header + " logic [3:0] " + name +
         "(input logic [3:0] d[]);\n"
         "    return d[0];\n"
         "  endfunction\n";
}

std::string Nettype() { return "  nettype logic [3:0] nt with res;\n"; }

struct Place {
  const char* name;
  std::string open;
  std::string close;
};

std::vector<Place> NettypePlaces() {
  return {
      {"module", "module m;\n", "endmodule\n"},
      {"interface", "interface i;\n",
       "endinterface\nmodule m;\n  i u();\nendmodule\n"},
      {"program", "program p;\n",
       "endprogram\nmodule m;\n  p u();\nendmodule\n"},
      {"generate block", "module m;\n  if (1) begin : g\n",
       "  end\nendmodule\n"},
      {"package", "package pk;\n", "endpackage\nmodule m;\nendmodule\n"},
      {"compilation unit", "", "module m;\nendmodule\n"},
  };
}

size_t ResolutionReports(const std::vector<Diagnostic>& diags) {
  size_t count = 0;
  for (const Diagnostic& diag : diags) {
    if (diag.message.find("resolution function") != std::string::npos) ++count;
  }
  return count;
}

TEST(NettypeWithClauseLookup, BareNameNamingNothingIsReportedInEveryPlace) {
  for (const Place& place : NettypePlaces()) {
    SCOPED_TRACE(place.name);
    ElabFixture f;
    const std::string kSrc = place.open + Nettype() + place.close;
    Elaborate(kSrc, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "resolution function 'res' of user-defined "
                              "nettype 'nt' does not exist",
                              LineHolding(kSrc, "nettype"), "6.6.7"));
  }
}

TEST(NettypeWithClauseLookup,
     BareNameNamingAFunctionOfItsScopeIsAcceptedInEveryPlace) {
  for (const Place& place : NettypePlaces()) {
    SCOPED_TRACE(place.name);
    ElabFixture f;
    Elaborate(place.open + Res() + Nettype() + place.close, f);
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(NettypeWithClauseLookup, BareNameReachesTheUnitAndImportedFunctions) {
  const std::string kPackage = "package pk;\n" + Res() + "endpackage\n";
  const std::vector<std::string> kAccepted = {
      Res() + "module m;\n" + Nettype() + "endmodule\n",
      kPackage + "module m;\n  import pk::res;\n" + Nettype() + "endmodule\n",
      kPackage + "module m;\n  import pk::*;\n" + Nettype() + "endmodule\n",
      kPackage + "import pk::*;\nmodule m;\n" + Nettype() + "endmodule\n",
  };
  for (const std::string& src : kAccepted) {
    SCOPED_TRACE(src);
    ElabFixture f;
    Elaborate(src, f);
    EXPECT_FALSE(f.has_errors);
  }
  ElabFixture f;
  const std::string kSrc =
      "package pk;\n" + Res("function automatic", "other") +
      "endpackage\nmodule m;\n  import pk::*;\n" + Nettype() + "endmodule\n";
  Elaborate(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "resolution function 'res' of user-defined "
                            "nettype 'nt' does not exist",
                            LineHolding(kSrc, "nettype"), "6.6.7"));
}

TEST(NettypeWithClauseLookup, BareNameReachesEnclosingAndInstantiatingScopes) {
  const std::vector<std::string> kAccepted = {
      "module m;\n" + Res() + "  if (1) begin : g\n" + Nettype() +
          "  end\nendmodule\n",
      "module c;\n" + Nettype() + "endmodule\nmodule m;\n" + Res() +
          "  c u();\nendmodule\n",
  };
  for (const std::string& src : kAccepted) {
    SCOPED_TRACE(src);
    ElabFixture f;
    Elaborate(src, f);
    EXPECT_FALSE(f.has_errors);
  }
  ElabFixture f;
  const std::string kSrc = "module c;\n" + Nettype() +
                           "endmodule\nmodule other;\n" + Res() +
                           "endmodule\nmodule m;\n  c u();\n  other o();\n"
                           "endmodule\n";
  Elaborate(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "resolution function 'res' of user-defined "
                            "nettype 'nt' does not exist",
                            2, "6.6.7"));
}

TEST(NettypeWithClauseLookup, NameReachingATaskIsReportedInEveryForm) {
  struct Form {
    std::string src;
    const char* written;
  };
  const std::vector<Form> kForms = {
      {"module m;\n  task res;\n  endtask\n" + Nettype() + "endmodule\n",
       "res"},
      {"module m;\n  import \"DPI-C\" task res();\n" + Nettype() +
           "endmodule\n",
       "res"},
      {"class C;\n  static task res;\n  endtask\nendclass\nmodule m;\n"
       "  nettype logic [3:0] nt with C::res;\nendmodule\n",
       "C::res"},
      {"package pk;\n  task res;\n  endtask\nendpackage\nmodule m;\n"
       "  nettype logic [3:0] nt with pk::res;\nendmodule\n",
       "pk::res"},
      {"task res;\nendtask\nmodule m;\n"
       "  nettype logic [3:0] nt with $unit::res;\nendmodule\n",
       "$unit::res"},
  };
  for (const Form& form : kForms) {
    SCOPED_TRACE(form.src);
    ElabFixture f;
    Elaborate(form.src, f);
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        std::string("resolution function '") + form.written +
            "' of user-defined nettype 'nt' names a task, not a function",
        LineHolding(form.src, "nettype"), "6.6.7"));
  }
}

TEST(NettypeWithClauseLookup, NameReachingAnImportedDpiFunctionIsReported) {
  const std::string kDpi =
      "import \"DPI-C\" function logic res(input logic d[]);\n";
  struct Form {
    std::string src;
    const char* written;
  };
  const std::vector<Form> kForms = {
      {"module m;\n  " + kDpi + Nettype() + "endmodule\n", "res"},
      {kDpi + "module m;\n  nettype logic [3:0] nt with $unit::res;\n"
              "endmodule\n",
       "$unit::res"},
  };
  for (const Form& form : kForms) {
    SCOPED_TRACE(form.src);
    ElabFixture f;
    Elaborate(form.src, f);
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        std::string("resolution function '") + form.written +
            "' of user-defined nettype 'nt' names an imported DPI function, "
            "not a SystemVerilog function declaration",
        LineHolding(form.src, "nettype"), "6.6.7"));
  }
}

TEST(NettypeWithClauseLookup, PackageAndUnitScopedNamesNamingNothingReported) {
  const std::string kUnitRes = Res();
  const std::string kPackage = "package pk;\n" + Res() + "endpackage\n";
  struct Form {
    std::string src;
    const char* written;
  };
  const std::vector<Form> kMissing = {
      {kPackage + "module m;\n  nettype logic [3:0] nt with pk::missing;\n"
                  "endmodule\n",
       "pk::missing"},
      {kUnitRes + "module m;\n  nettype logic [3:0] nt with $unit::missing;\n"
                  "endmodule\n",
       "$unit::missing"},
  };
  for (const Form& form : kMissing) {
    SCOPED_TRACE(form.src);
    ElabFixture f;
    Elaborate(form.src, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              std::string("resolution function '") +
                                  form.written +
                                  "' of user-defined nettype 'nt' does not "
                                  "exist",
                              LineHolding(form.src, "nettype"), "6.6.7"));
  }
  const std::vector<std::string> kFound = {
      kPackage +
          "module m;\n  nettype logic [3:0] nt with pk::res;\n"
          "endmodule\n",
      kUnitRes +
          "module m;\n  nettype logic [3:0] nt with $unit::res;\n"
          "endmodule\n",
  };
  for (const std::string& src : kFound) {
    SCOPED_TRACE(src);
    ElabFixture f;
    Elaborate(src, f);
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(NettypeWithClauseLookup, AliasOfANettypeNamingNothingAddsNoReport) {
  ElabFixture f;
  Elaborate("module m;\n" + Nettype() +
                "  nettype nt al;\n"
                "  al n;\n"
                "endmodule\n",
            f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "resolution function 'res' of user-defined "
                            "nettype 'nt' does not exist",
                            2, "6.6.7"));
  EXPECT_EQ(ResolutionReports(f.diag.Diagnostics()), 1u);
}

struct RuleCase {
  const char* rule;
  std::string function;
  const char* message;
  const char* at;
};

std::vector<RuleCase> BrokenRules() {
  return {
      {"two arguments",
       "  function automatic logic [3:0] res(input logic [3:0] a[],\n"
       "                                     input logic [3:0] b[]);\n"
       "    return a[0];\n  endfunction\n",
       "shall take a single input argument", "nettype"},
      {"an output argument",
       "  function automatic logic [3:0] res(output logic [3:0] d[]);\n"
       "    return 4'h0;\n  endfunction\n",
       "and this one is not declared input", "nettype"},
      {"a fixed-size argument",
       "  function automatic logic [3:0] res(input logic [3:0] d[2]);\n"
       "    return d[0];\n  endfunction\n",
       "an argument whose type is a dynamic array, not a fixed-size",
       "nettype"},
      {"a write to its argument",
       "  function automatic logic [3:0] res(input logic [3:0] d[]);\n"
       "    d[0] = 4'h0;\n    return d[1];\n  endfunction\n",
       "writes to or resizes its driver array 'd'", "d[0] ="},
      {"a write outside itself",
       "  int calls;\n"
       "  function automatic logic [3:0] res(input logic [3:0] d[]);\n"
       "    calls = calls + 1;\n    return d[0];\n  endfunction\n",
       "has a side effect: it writes 'calls'", "calls = calls"},
  };
}

std::string InPackageOrUnit(const std::string& body, bool in_package) {
  if (in_package)
    return "package pk;\n" + body + "endpackage\nmodule m;\nendmodule\n";
  return body + "module m;\nendmodule\n";
}

TEST(NettypeResolutionRulesInPackageAndUnit, EachBrokenRuleIsReported) {
  for (const RuleCase& rule : BrokenRules()) {
    for (const bool kInPackage : {true, false}) {
      SCOPED_TRACE(std::string(rule.rule) +
                   (kInPackage ? " in a package" : " in the unit"));
      const std::string kSrc =
          InPackageOrUnit(rule.function + Nettype(), kInPackage);
      ElabFixture f;
      Elaborate(kSrc, f);
      EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), rule.message,
                                LineHolding(kSrc, rule.at), "6.6.7"));
    }
  }
}

TEST(NettypeResolutionRulesInPackageAndUnit,
     NonStaticClassMethodIsReportedAndAStaticOneAccepted) {
  for (const bool kStatic : {false, true}) {
    for (const bool kInPackage : {true, false}) {
      SCOPED_TRACE(std::string(kStatic ? "static" : "non-static") +
                   (kInPackage ? " in a package" : " in the unit"));
      const std::string kBody =
          "  class C;\n" + Res(kStatic ? "static function" : "function") +
          "  endclass\n  nettype logic [3:0] nt with C::res;\n";
      const std::string kSrc = InPackageOrUnit(kBody, kInPackage);
      ElabFixture f;
      Elaborate(kSrc, f);
      if (kStatic) {
        EXPECT_FALSE(f.has_errors);
      } else {
        EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                                  "resolution function 'res' of user-defined "
                                  "nettype 'nt' shall be a static class method",
                                  LineHolding(kSrc, "nettype"), "6.6.7"));
      }
    }
  }
}

}  // namespace
