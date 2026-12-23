#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

::testing::AssertionResult NettypeReported(const std::string& src,
                                           uint32_t line) {
  ElabFixture f;
  Elaborate(src, f);
  return ReportedError(f.diag.Diagnostics(),
                       "data type of user-defined nettype 'n' is not a legal "
                       "nettype data type",
                       line, "6.6.7");
}

TEST(NettypeDataTypePlaces, PackageNettype) {
  EXPECT_TRUE(
      NettypeReported("package p;\n"
                      "  nettype string n;\n"
                      "endpackage\n"
                      "module m;\n"
                      "endmodule\n",
                      2));
  EXPECT_TRUE(
      NettypeReported("package p;\n"
                      "  nettype chandle n;\n"
                      "endpackage\n"
                      "module m;\n"
                      "endmodule\n",
                      2));
  EXPECT_TRUE(
      ElabOk("package p;\n"
             "  nettype real n;\n"
             "endpackage\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(NettypeDataTypePlaces, CompilationUnitNettype) {
  EXPECT_TRUE(
      NettypeReported("nettype string n;\n"
                      "module m;\n"
                      "endmodule\n",
                      1));
  EXPECT_TRUE(
      NettypeReported("typedef event e_t;\n"
                      "nettype e_t n;\n"
                      "module m;\n"
                      "endmodule\n",
                      2));
  EXPECT_TRUE(
      ElabOk("typedef struct { real r; bit b; } ok_t;\n"
             "nettype ok_t n;\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(NettypeDataTypePlaces, BlockAndClassNettype) {
  EXPECT_TRUE(
      NettypeReported("module m;\n"
                      "  initial begin\n"
                      "    nettype string n;\n"
                      "  end\n"
                      "endmodule\n",
                      3));
  EXPECT_TRUE(
      NettypeReported("module m;\n"
                      "  class C;\n"
                      "    nettype string n;\n"
                      "  endclass\n"
                      "endmodule\n",
                      3));
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  initial begin\n"
             "    nettype real n;\n"
             "  end\n"
             "endmodule\n"));
}

TEST(NettypeDataTypePlaces, CovergroupNamedFromEachPlace) {
  EXPECT_TRUE(
      NettypeReported("package p;\n"
                      "  covergroup cg;\n"
                      "  endgroup\n"
                      "  nettype cg n;\n"
                      "endpackage\n"
                      "module m;\n"
                      "endmodule\n",
                      4));
  EXPECT_TRUE(
      NettypeReported("covergroup cg;\n"
                      "endgroup\n"
                      "nettype cg n;\n"
                      "module m;\n"
                      "endmodule\n",
                      3));
  EXPECT_TRUE(
      NettypeReported("module m;\n"
                      "  covergroup cg;\n"
                      "  endgroup\n"
                      "  initial begin\n"
                      "    nettype cg n;\n"
                      "  end\n"
                      "endmodule\n",
                      5));
}

std::string Filled(std::string_view text, std::string_view mark,
                   std::string_view with) {
  std::string out(text);
  for (std::size_t at = out.find(mark); at != std::string::npos;
       at = out.find(mark, at + with.size())) {
    out.replace(at, mark.size(), with);
  }
  return out;
}

struct NettypeSource {
  std::string_view outer;
  std::string_view import_decl;
  std::string_view scope;
};

constexpr NettypeSource kNettypeSources[] = {
    {"DECLS", "", ""},
    {"package pk;\nDECLSendpackage\n", "", "pk::"},
    {"package pk;\nDECLSendpackage\n", "import pk::*; ", ""},
    {"package pk;\nDECLSendpackage\n", "import pk::nr, pk::pl; ", ""},
    {"package pk;\nDECLSendpackage\nimport pk::*;\n", "", ""},
};

void ExpectPortsAccepted(std::string_view declarations,
                         const NettypeSource& source, std::string_view child) {
  for (std::string_view name : {"nr", "pl"}) {
    const std::string kSrc =
        Filled(Filled(Filled(source.outer, "DECLS", declarations) +
                          std::string(child) +
                          "module t; IMPORTNAME w; c u(w); endmodule\n",
                      "IMPORT", source.import_decl),
               "NAME", std::string(source.scope) + std::string(name));
    SCOPED_TRACE(kSrc);
    ElabFixture f;
    ElaborateSrc(kSrc, f, "t");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(NettypePort, TakesTheNettypesDataTypeWhereverTheNettypeIsDeclared) {
  constexpr std::string_view kDecls =
      "typedef struct { real a; int b; } st;\n"
      "function automatic TYPE rs(input TYPE d[]); return d[0]; endfunction\n"
      "nettype TYPE nr with rs;\n"
      "nettype TYPE pl;\n";
  for (std::string_view type : {"real", "shortreal", "bit", "int", "st"}) {
    const std::string kTyped = Filled(kDecls, "TYPE", type);
    for (const NettypeSource& source : kNettypeSources) {
      for (std::string_view child :
           {"module c IMPORT(inout NAME p); endmodule\n",
            "module c IMPORT(input NAME p); endmodule\n",
            "module c IMPORT(output NAME p); endmodule\n",
            "module c IMPORT(p); inout NAME p; endmodule\n",
            "module c IMPORT(p); input NAME p; endmodule\n"}) {
        ExpectPortsAccepted(kTyped, source, child);
      }
    }
  }
}

TEST(NettypePort, ANetKeywordOrVarBeforeTheNameLeavesTheBuiltInNetsRule) {
  for (std::string_view port : {"input wire nr p", "input var nr p"}) {
    SCOPED_TRACE(port);
    ElabFixture f;
    ElaborateSrc(
        "nettype real nr;\nmodule t(" + std::string(port) + ");\nendmodule\n",
        f, "t");
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "net data type must be 4-state", 2, "6.7.1"));
  }
}

TEST(NettypeResolution, ABoundOfTheFunctionsClassMatchesTheNettypes) {
  EXPECT_TRUE(
      ElabOk("class C;\n"
             "  localparam int N = 2;\n"
             "  typedef real a_t [N];\n"
             "  static function automatic a_t res(input a_t d[]);\n"
             "    return d[0];\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "  nettype C::a_t w with C::res;\n"
             "  typedef real b_t [2];\n"
             "  nettype b_t v with C::res;\n"
             "endmodule\n"));
}

}  // namespace
