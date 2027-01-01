#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_designs_reported.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

::testing::AssertionResult UnresolvedReported(const std::string& src,
                                              std::string_view net,
                                              std::string_view nettype,
                                              uint32_t line) {
  ElabFixture f;
  ElaborateWithPreprocessor(src, f);
  return ReportedError(
      f.diag.Diagnostics(),
      std::format("net '{}' of nettype '{}' has no resolution function, so it "
                  "cannot have multiple drivers",
                  net, nettype),
      line, "6.6.7");
}

std::string Fn() {
  return "  function automatic logic [3:0] ored(input logic [3:0] d[]);\n"
         "    ored = 0;\n"
         "    foreach (d[i]) ored |= d[i];\n"
         "  endfunction\n";
}

TEST(UnresolvedNettypeDrivers, TwoContinuousAssignmentsInAModule) {
  EXPECT_TRUE(
      UnresolvedReported("module t;\n"
                         "  nettype logic [3:0] nt;\n"
                         "  nt n;\n"
                         "  assign n = 4'h1;\n"
                         "  assign n = 4'h2;\n"
                         "endmodule\n",
                         "n", "nt", 5));
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  nettype logic [3:0] nt;\n"
             "  nt n;\n"
             "  assign n = 4'h1;\n"
             "endmodule\n"));
  EXPECT_TRUE(ElabOk("module t;\n" + Fn() +
                     "  nettype logic [3:0] nt with ored;\n"
                     "  nt n;\n"
                     "  assign n = 4'h1;\n"
                     "  assign n = 4'h2;\n"
                     "endmodule\n"));
}

TEST(UnresolvedNettypeDrivers, ADeclarationAssignmentIsADriver) {
  EXPECT_TRUE(
      UnresolvedReported("module t;\n"
                         "  nettype logic [3:0] nt;\n"
                         "  nt n = 4'h1;\n"
                         "  assign n = 4'h2;\n"
                         "endmodule\n",
                         "n", "nt", 4));
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  nettype logic [3:0] nt;\n"
             "  nt n = 4'h1;\n"
             "endmodule\n"));
}

struct Place {
  const char* name;
  std::string open;
  std::string close;
};

std::vector<Place> NetPlaces() {
  return {
      {"interface", "interface i;\n",
       "endinterface\nmodule t;\n  i u();\nendmodule\n"},
      {"program", "program p;\n",
       "endprogram\nmodule t;\n  p u();\nendmodule\n"},
      {"if generate block", "module t;\n  if (1) begin : g\n",
       "  end\nendmodule\n"},
      {"case generate block", "module t;\n  case (1)\n    1: begin : g\n",
       "    end\n  endcase\nendmodule\n"},
      {"loop generate block",
       "module t;\n  for (genvar k = 0; k < 1; k++) begin : g\n",
       "  end\nendmodule\n"},
  };
}

TEST(UnresolvedNettypeDrivers, EveryPlaceANetIsDeclared) {
  const std::string kDecl =
      "  nettype logic [3:0] nt;\n"
      "  nt n;\n"
      "  assign n = 4'h1;\n";
  for (const Place& place : NetPlaces()) {
    SCOPED_TRACE(place.name);
    const std::string kTwo =
        place.open + kDecl + "  assign n = 4'h2;\n" + place.close;
    EXPECT_TRUE(UnresolvedReported(kTwo, "n", "nt",
                                   LineHolding(kTwo, "assign n = 4'h2")));
    EXPECT_TRUE(ElabOk(place.open + kDecl + place.close));
  }
}

TEST(UnresolvedNettypeDrivers, ALoopOfTwoIterationsDrivesTwice) {
  EXPECT_TRUE(
      UnresolvedReported("module t;\n"
                         "  nettype logic [3:0] nt;\n"
                         "  nt n;\n"
                         "  for (genvar k = 0; k < 2; k++) begin : g\n"
                         "    assign n = 4'h1;\n"
                         "  end\n"
                         "endmodule\n",
                         "n", "nt", 5));
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  nettype logic [3:0] nt;\n"
             "  nt n;\n"
             "  for (genvar k = 0; k < 1; k++) begin : g\n"
             "    assign n = 4'h1;\n"
             "  end\n"
             "endmodule\n"));
}

TEST(UnresolvedNettypeDrivers, EachNetOfAnArrayIsDrivenApart) {
  EXPECT_TRUE(
      UnresolvedReported("module t;\n"
                         "  nettype logic [3:0] nt;\n"
                         "  nt m [2];\n"
                         "  assign m[0] = 4'h1;\n"
                         "  assign m[0] = 4'h2;\n"
                         "endmodule\n",
                         "m", "nt", 5));
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  nettype logic [3:0] nt;\n"
             "  nt m [2];\n"
             "  assign m[0] = 4'h1;\n"
             "  assign m[1] = 4'h2;\n"
             "endmodule\n"));
  const std::string kUnit =
      "nettype logic [3:0] nt;\nnt m [2];\n"
      "module d;\n  assign m[0] = 4'h1;\nendmodule\n";
  const std::string kTop = "module t;\n  d x();\n  e y();\nendmodule\n";
  EXPECT_TRUE(UnresolvedReported(
      kUnit + "module e;\n  assign m[0] = 4'h2;\nendmodule\n" + kTop, "m", "nt",
      7));
  EXPECT_TRUE(
      ElabOk(kUnit + "module e;\n  assign m[1] = 4'h2;\nendmodule\n" + kTop));
}

TEST(UnresolvedNettypeDrivers, AnOutputPortAssignedTwiceInItsModule) {
  EXPECT_TRUE(
      UnresolvedReported("nettype logic [3:0] nt;\n"
                         "module t(output nt o);\n"
                         "  assign o = 4'h1;\n"
                         "  assign o = 4'h2;\n"
                         "endmodule\n",
                         "o", "nt", 4));
  EXPECT_TRUE(
      ElabOk("nettype logic [3:0] nt;\n"
             "module t(output nt o);\n"
             "  assign o = 4'h1;\n"
             "endmodule\n"));
}

TEST(UnresolvedNettypeDrivers, OutputsOfTwoInstancesDriveOneNet) {
  const std::string kChild =
      "nettype logic [3:0] nt;\n"
      "module c(output nt o);\n"
      "  assign o = 4'h1;\n"
      "endmodule\n";
  EXPECT_TRUE(UnresolvedReported(kChild + "module t;\n"
                                          "  nt n;\n"
                                          "  c x(n);\n"
                                          "  c y(n);\n"
                                          "endmodule\n",
                                 "n", "nt", 8));
  EXPECT_TRUE(UnresolvedReported(kChild + "module t;\n"
                                          "  nt n;\n"
                                          "  assign n = 4'h2;\n"
                                          "  c x(n);\n"
                                          "endmodule\n",
                                 "n", "nt", 8));
  EXPECT_TRUE(ElabOk(kChild + "module t;\n"
                              "  nt n;\n"
                              "  c x(n);\n"
                              "endmodule\n"));
}

TEST(UnresolvedNettypeDrivers, AGateOutputIsADriver) {
  EXPECT_TRUE(
      UnresolvedReported("module t(input logic a);\n"
                         "  nettype logic nt;\n"
                         "  nt n;\n"
                         "  buf (n, a);\n"
                         "  assign n = 1'b0;\n"
                         "endmodule\n",
                         "n", "nt", 5));
  EXPECT_TRUE(
      ElabOk("module t(input logic a);\n"
             "  nettype logic nt;\n"
             "  nt n;\n"
             "  buf (n, a);\n"
             "endmodule\n"));
}

TEST(UnresolvedNettypeDrivers, ACheckerOutputArgumentIsADriver) {
  const std::string kChecker =
      "checker c(output logic o);\n"
      "  assign o = 1'b1;\n"
      "endchecker\n";
  EXPECT_TRUE(UnresolvedReported(kChecker + "module t;\n"
                                            "  nettype logic nt;\n"
                                            "  nt n;\n"
                                            "  assign n = 1'b0;\n"
                                            "  c x(n);\n"
                                            "endmodule\n",
                                 "n", "nt", 8));
  EXPECT_TRUE(ElabOk(kChecker + "module t;\n"
                                "  nettype logic nt;\n"
                                "  nt n;\n"
                                "  c x(n);\n"
                                "endmodule\n"));
}

TEST(UnresolvedNettypeDrivers, ACompilationUnitNetDrivenFromTwoPlaces) {
  const std::string kUnit = "nettype logic [3:0] nt;\nnt n;\n";
  const std::string kDriver = "module d;\n  assign n = 4'h1;\nendmodule\n";
  EXPECT_TRUE(
      UnresolvedReported(kUnit + kDriver +
                             "module e;\n  assign n = 4'h2;\nendmodule\n"
                             "module t;\n  d x();\n  e y();\nendmodule\n",
                         "n", "nt", 7));
  EXPECT_TRUE(UnresolvedReported(
      kUnit + kDriver + "module t;\n  d x();\n  d y();\nendmodule\n", "n", "nt",
      4));
  EXPECT_TRUE(ElabOk(kUnit + kDriver + "module t;\n  d x();\nendmodule\n"));
}

std::string PackageNetSource(const std::string& package,
                             const std::string& scoped, const char* imports,
                             const std::string& top) {
  return package + scoped + "module e;\n" + imports +
         "  assign n = 4'h2;\nendmodule\n" + top;
}

TEST(UnresolvedNettypeDrivers, APackageNetDrivenFromTwoModules) {
  const std::string kPackage =
      "package P;\n  nettype logic [3:0] nt;\n  nt n;\n  logic [3:0] v;\n"
      "endpackage\n";
  const std::string kScoped = "module d;\n  assign P::n = 4'h1;\nendmodule\n";
  const std::string kTop = "module t;\n  d x();\n  e y();\nendmodule\n";
  for (const char* imports :
       {"  import P::*;\n", "  import P::nt;\n  import P::n;\n"}) {
    SCOPED_TRACE(imports);
    const std::string kSrc = PackageNetSource(kPackage, kScoped, imports, kTop);
    EXPECT_TRUE(UnresolvedReported(kSrc, "n", "P::nt",
                                   LineHolding(kSrc, "assign n = 4'h2")));
  }
  EXPECT_TRUE(ElabOk(kPackage + kScoped + "module t;\n  d x();\nendmodule\n"));
  EXPECT_TRUE(ElabOk(kPackage + "wire w;\n" + kScoped +
                     "module e;\n  import P::*;\n  assign w = 1'b1;\n"
                     "  assign P::v = 4'h3;\nendmodule\n" +
                     kTop));
}

TEST(UnresolvedNettypeDrivers, EveryWayOfNamingTheNettype) {
  struct Form {
    std::string src;
    const char* nettype;
  };
  const std::string kTwo =
      " n;\n  assign n = 4'h1;\n  assign n = 4'h2;\nendmodule\n";
  const std::string kPackage =
      "package P;\n  nettype logic [3:0] nt;\nendpackage\n";
  const std::vector<Form> kForms = {
      {"module t;\n  nettype logic [3:0] nt;\n  nettype nt al;\n  al" + kTwo,
       "al"},
      {kPackage + "module t;\n  P::nt" + kTwo, "P::nt"},
      {kPackage + "module t;\n  import P::*;\n  nt" + kTwo, "nt"},
      {"nettype logic [3:0] nt;\nmodule t;\n  $unit::nt" + kTwo, "$unit::nt"},
  };
  for (const Form& form : kForms) {
    SCOPED_TRACE(form.src);
    EXPECT_TRUE(UnresolvedReported(form.src, "n", form.nettype,
                                   LineHolding(form.src, "assign n = 4'h2")));
  }
  EXPECT_TRUE(ElabOk("module t;\n" + Fn() +
                     "  nettype logic [3:0] nt with ored;\n"
                     "  nettype nt al;\n  al" +
                     kTwo));
}

TEST(UnresolvedNettypeDrivers, EveryKindOfDataType) {
  struct Kind {
    const char* declarations;
    const char* value;
  };
  const std::vector<Kind> kKinds = {
      {"  nettype logic [3:0] nt;\n", "4'h1"},
      {"  nettype int nt;\n", "1"},
      {"  nettype real nt;\n", "1.5"},
      {"  typedef struct { int a; real b; } S;\n  nettype S nt;\n",
       "'{1, 2.0}"},
  };
  for (const Kind& kind : kKinds) {
    SCOPED_TRACE(kind.declarations);
    const std::string kSrc = std::string("module t;\n") + kind.declarations +
                             "  nt n;\n  assign n = " + kind.value +
                             ";\n  assign n = " + kind.value + ";\nendmodule\n";
    EXPECT_TRUE(UnresolvedReported(kSrc, "n", "nt",
                                   LinesHolding(kSrc, "assign n").back()));
  }
}

TEST(UnresolvedNettypeThroughPorts, ASecondDriverIsReported) {
  ExpectEachReported("6.6.7",
                     {
                         {R"(nettype real nt;
module m(output nt o);
  assign o = 1.0;
endmodule
module t;
  nt o;
  m u(.o(o));
  m v(.o(o));
endmodule
)",
                          "net 'o' of nettype 'nt' has no resolution function, "
                          "so it cannot have multiple drivers",
                          8},
                     });
}

}  // namespace
