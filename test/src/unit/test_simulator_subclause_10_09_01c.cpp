#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

struct DefaultCase {
  std::string_view pattern;
  std::string_view printed;
};

using CaseList = std::vector<DefaultCase>;

struct ArrayFamily {
  bool elements;
  std::string_view dims;
  std::vector<std::string_view> leaves;
};

struct PlaceRun {
  std::string src;
  std::string expected;
};

constexpr std::string_view kHelpers =
    "  typedef int row_t [3];\n"
    "  typedef int rev_t [2:0];\n"
    "  typedef row_t grid_t;\n"
    "  typedef int qrow_t [$];\n"
    "  localparam int r [3] = '{1, 2, 3};\n"
    "  localparam int row [3] = '{4, 5, 6};\n"
    "  localparam int q1 [$] = '{7};\n"
    "  localparam int r1 [1] = '{8};\n"
    "  localparam int sv = 2;\n"
    "  localparam int m [2][3] = '{'{0, 0, 0}, '{4, 5, 6}};\n"
    "  localparam int s6 [6] = '{1, 2, 3, 4, 5, 6};\n";

constexpr std::string_view kModuleHelpers =
    "  int mr [3] = '{1, 2, 3};\n"
    "  int mrow [3] = '{4, 5, 6};\n"
    "  int mq1 [$] = '{7};\n"
    "  int mr1 [1] = '{8};\n"
    "  int msv = 2;\n"
    "  int mm [2][3] = '{'{0, 0, 0}, '{4, 5, 6}};\n"
    "  int ms6 [6] = '{1, 2, 3, 4, 5, 6};\n";

std::string Expand(std::string_view text, std::string_view var_prefix,
                   std::string_view scope_prefix) {
  std::string out;
  for (char c : text) {
    if (c == '~') {
      out += var_prefix;
    } else if (c == '@') {
      out += scope_prefix;
    } else {
      out += c;
    }
  }
  return out;
}

std::string Display(const std::string& name,
                    const std::vector<std::string_view>& leaves) {
  std::string format;
  std::string args;
  for (std::string_view leaf : leaves) {
    format += format.empty() ? "%0d" : " %0d";
    args += ", " + name + std::string(leaf);
  }
  return "    $display(\"" + format + "\"" + args + ");\n";
}

std::string ElementLiteral(const CaseList& cases, bool keyed,
                           std::string_view var_prefix,
                           std::string_view scope_prefix) {
  std::string text = "'{";
  for (size_t i = 0; i < cases.size(); ++i) {
    if (i > 0) text += ", ";
    if (keyed) text += std::to_string(i + 1) + ": ";
    text += Expand(cases[i].pattern, var_prefix, scope_prefix);
  }
  return text + "}";
}

std::string Decls(const ArrayFamily& family, const CaseList& cases) {
  const std::string kDims(family.dims);
  if (family.elements) {
    return "  int g [int]" + kDims + " = " +
           ElementLiteral(cases, true, "", "") + ";\n  int q [$]" + kDims +
           " = " + ElementLiteral(cases, false, "", "") + ";\n  int d []" +
           kDims + " = " + ElementLiteral(cases, false, "", "") + ";\n";
  }
  std::string decls;
  for (size_t i = 0; i < cases.size(); ++i) {
    decls += "  int a" + std::to_string(i) + " " + kDims + " = " +
             Expand(cases[i].pattern, "", "") + ";\n";
  }
  return decls;
}

std::string Assigns(const ArrayFamily& family, const CaseList& cases,
                    std::string_view scope) {
  const std::string kScope(scope);
  if (family.elements) {
    return "    " + kScope + "g = " + ElementLiteral(cases, true, "m", scope) +
           ";\n    " + kScope +
           "q = " + ElementLiteral(cases, false, "m", scope) + ";\n    " +
           kScope + "d = " + ElementLiteral(cases, false, "m", scope) + ";\n";
  }
  std::string assigns;
  for (size_t i = 0; i < cases.size(); ++i) {
    assigns += "    " + kScope + "a" + std::to_string(i) + " = " +
               Expand(cases[i].pattern, "m", scope) + ";\n";
  }
  return assigns;
}

std::string Reads(const ArrayFamily& family, const CaseList& cases,
                  std::string_view scope) {
  const std::string kScope(scope);
  std::string reads;
  for (size_t i = 0; i < cases.size(); ++i) {
    if (!family.elements) {
      reads += Display(kScope + "a" + std::to_string(i), family.leaves);
      continue;
    }
    reads +=
        Display(kScope + "g[" + std::to_string(i + 1) + "]", family.leaves);
    reads += Display(kScope + "q[" + std::to_string(i) + "]", family.leaves);
    reads += Display(kScope + "d[" + std::to_string(i) + "]", family.leaves);
  }
  return reads;
}

std::string Printed(const ArrayFamily& family, const CaseList& cases) {
  std::string printed;
  for (const DefaultCase& c : cases) {
    const std::string kLine = std::format("{}\n", c.printed);
    const int kCopies = family.elements ? 3 : 1;
    for (int i = 0; i < kCopies; ++i) printed += kLine;
  }
  return printed;
}

std::string Body(const ArrayFamily& family, const CaseList& cases,
                 std::string_view scope, bool assigned) {
  return std::string(kModuleHelpers) + "  initial begin\n" +
         (assigned ? Assigns(family, cases, scope) : std::string()) +
         Reads(family, cases, scope) + "  end\n";
}

std::vector<PlaceRun> PlaceRuns(const ArrayFamily& family,
                                const CaseList& cases, bool assigned) {
  const std::string kDecls = std::string(kHelpers) + Decls(family, cases);
  return {
      {"module t;\n" + kDecls + Body(family, cases, "", assigned) +
           "endmodule\n",
       Printed(family, cases)},
      {"package pk;\n" + std::string(kHelpers) + Decls(family, cases) +
           "endpackage\nmodule t;\n" + Body(family, cases, "pk::", assigned) +
           "endmodule\n",
       Printed(family, cases)},
      {kDecls + "module t;\n" + Body(family, cases, "", assigned) +
           "endmodule\n",
       Printed(family, cases)},
  };
}

void ExpectEachPlacePrints(const ArrayFamily& family, const CaseList& cases) {
  for (bool assigned : {false, true}) {
    for (const PlaceRun& run : PlaceRuns(family, cases, assigned)) {
      SimFixture f;
      EXPECT_EQ(RunCapture(run.src, f), run.expected) << run.src;
      EXPECT_FALSE(f.has_errors) << run.src;
    }
  }
}

CaseList SubarrayCases() {
  return {
      {"'{0: ~r, default: @row_t'{1, 2, 3}}", "1 2 3 1 2 3"},
      {"'{0: ~r, default: ~row}", "1 2 3 4 5 6"},
      {"'{0: ~r, default: 4}", "1 2 3 4 4 4"},
      {"'{0: ~r, default: ~sv}", "1 2 3 2 2 2"},
      {"'{0: ~r, default: {32'd7, 32'd8, 32'd9}}", "1 2 3 9 9 9"},
      {"'{0: ~r, default: ~q1}", "1 2 3 7 7 7"},
      {"'{0: ~r, default: ~r1}", "1 2 3 8 8 8"},
      {"'{0: ~r, default: ~m[1]}", "1 2 3 4 5 6"},
      {"'{0: ~r, @row_t: ~row, default: 0}", "1 2 3 4 5 6"},
      {"'{0: ~r, @rev_t: ~row, default: 3}", "1 2 3 3 3 3"},
      {"'{0: ~r, @qrow_t: ~row, default: 3}", "1 2 3 3 3 3"},
      {"'{0: ~r, @grid_t: ~row, default: 0}", "1 2 3 4 5 6"},
      {"'{0: ~r, default: @grid_t'{7, 8, 9}}", "1 2 3 7 8 9"},
  };
}

std::vector<std::string_view> TwoByThreeLeaves() {
  return {"[0][0]", "[0][1]", "[0][2]", "[1][0]", "[1][1]", "[1][2]"};
}

TEST(SubarrayDefaultPlacement, AnElementArraysDefaultFillsASubarrayByItsType) {
  ExpectEachPlacePrints({true, "[2][3]", TwoByThreeLeaves()}, SubarrayCases());
}

TEST(SubarrayDefaultPlacement, AFixedArraysDefaultFillsASubarrayByItsType) {
  CaseList cases = SubarrayCases();
  cases.push_back({"'{0: {1, 2, 3}, default: 0}", "1 2 3 0 0 0"});
  ExpectEachPlacePrints({false, "[2][3]", TwoByThreeLeaves()}, cases);
}

TEST(ElementArraySubarrayItem, ASelectOrSliceFillsItsSubarray) {
  const CaseList kCases = {
      {"'{~m[1], ~r}", "4 5 6 1 2 3"},
      {"'{~s6[3:5], ~s6[0:2]}", "4 5 6 1 2 3"},
      {"'{0: ~s6[0:2], default: ~m[1]}", "1 2 3 4 5 6"},
  };
  ExpectEachPlacePrints({true, "[2][3]", TwoByThreeLeaves()}, kCases);
}

TEST(SubarrayDefaultPlacement, AnElementArraysDefaultArrayIsCastToEachInt) {
  const CaseList kCases = {
      {"'{default: ~q1}", "7 7"},
      {"'{default: ~r1}", "8 8"},
      {"'{int: ~q1}", "7 7"},
      {"'{0: 5, default: ~q1}", "5 7"},
  };
  ExpectEachPlacePrints({true, "[2]", {"[0]", "[1]"}}, kCases);
}

TEST(SubarrayDefaultPlacement,
     AOneDimensionalArraysDefaultArrayIsCastToEachElement) {
  const CaseList kCases = {
      {"'{default: ~q1}", "7 7 7"},
      {"'{default: ~r1}", "8 8 8"},
      {"'{int: ~q1}", "7 7 7"},
      {"'{1: 5, default: ~q1}", "7 5 7"},
  };
  ExpectEachPlacePrints({false, "[3]", {"[0]", "[1]", "[2]"}}, kCases);
}

constexpr std::string_view kWrongSizeTargets[] = {
    "int g [int][2][3]#'{1: '{default: qv}}",
    "int q [$][2][3]#'{'{default: qv}}",
    "int d [][2][3]#'{'{default: qv}}",
    "int f [int][2]#'{1: '{default: qv}}",
    "int fq [$][2]#'{'{default: qv}}",
    "int fd [][2]#'{'{default: qv}}",
    "int a [2][3]#'{default: qv}",
    "int b [2][3]#'{int: qv}",
    "int c [3]#'{default: qv}",
};

struct WrongSizeRun {
  std::string src;
  std::string message;
  uint32_t line;
};

std::string WrongSizeMessage(uint32_t width) {
  return std::format(
      "the {}-bit value for a type or default key cannot be cast to its "
      "32-bit element",
      width);
}

struct WrongSizeTarget {
  std::string decl;
  std::string name;
  std::string value;
};

struct WrongSizePlace {
  std::string_view text;
  uint32_t width;
  uint32_t line;
};

constexpr WrongSizePlace kWrongSizePlaces[] = {
    {"module t;\n  int qv [$];\n  @ = !;\nendmodule\n", 0, 3},
    {"module t;\n  int qv [$] = '{1, 2, 3};\n  @;\n  initial ^ = !;\n"
     "endmodule\n",
     96, 4},
    {"package pk;\n  int qv [$];\n  @ = !;\nendpackage\nmodule t;\n"
     "endmodule\n",
     0, 3},
    {"package pk;\n  @;\nendpackage\nmodule t;\n"
     "  int qv [$] = '{1, 2, 3};\n  initial pk::^ = !;\nendmodule\n",
     96, 6},
    {"int qv [$];\n@ = !;\nmodule t;\nendmodule\n", 0, 2},
    {"@;\nmodule t;\n  int qv [$] = '{1, 2, 3};\n  initial ^ = !;\n"
     "endmodule\n",
     96, 4},
};

std::string PlaceTarget(std::string_view text, const WrongSizeTarget& t) {
  std::string out;
  for (char ch : text) {
    if (ch == '@') {
      out += t.decl;
    } else if (ch == '^') {
      out += t.name;
    } else if (ch == '!') {
      out += t.value;
    } else {
      out += ch;
    }
  }
  return out;
}

std::vector<WrongSizeRun> WrongSizeRuns() {
  std::vector<WrongSizeRun> runs;
  for (std::string_view target : kWrongSizeTargets) {
    const size_t kSplit = target.find('#');
    const std::string kDecl(target.substr(0, kSplit));
    const size_t kNameEnd = kDecl.find(' ', 4);
    const WrongSizeTarget kTarget = {kDecl, kDecl.substr(4, kNameEnd - 4),
                                     std::string(target.substr(kSplit + 1))};
    for (const WrongSizePlace& place : kWrongSizePlaces) {
      runs.push_back({PlaceTarget(place.text, kTarget),
                      WrongSizeMessage(place.width), place.line});
    }
  }
  return runs;
}

TEST(SubarrayDefaultPlacement, AQueueDefaultOfAnotherSizeIsARunTimeError) {
  for (const WrongSizeRun& run : WrongSizeRuns()) {
    SimFixture f;
    RunCapture(run.src, f);
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(), run.message, run.line, "6.24.3"))
        << run.src;
  }
}

constexpr std::string_view kScopedRenames[] = {
    "'{0: r, grid_t: row, default: 0}",
    "'{0: r, default: grid_t'{7, 8, 9}}",
    "'{0: r, ugrid_t: row, default: 0}",
    "'{0: r, default: ugrid_t'{7, 8, 9}}",
    "'{0: r, pk::row_t: row, default: 0}",
};

struct RenameDesign {
  std::string header;
  std::string element_items;
  std::vector<std::string> patterns;
  std::string expected;
  std::string_view element;
  std::string_view ports;
  std::string_view trailer;
};

std::string RenameDesignSource(const RenameDesign& design, bool assigned) {
  const std::string kElement(design.element);
  std::string decls = design.header + kElement + " t" +
                      std::string(design.ports) + ";\n" + design.element_items +
                      "  localparam int r [3] = '{1, 2, 3};\n"
                      "  localparam int row [3] = '{4, 5, 6};\n";
  std::string body = "  initial begin\n";
  size_t index = 0;
  for (const std::string& pattern : design.patterns) {
    const std::string kName = "a" + std::to_string(index++);
    decls += "  int " + kName + " [2][3]";
    if (!assigned) decls += " = " + pattern;
    decls += ";\n";
    if (assigned) body += std::format("    {} = {};\n", kName, pattern);
    body += Display(kName, TwoByThreeLeaves());
  }
  return decls + body + "  end\nend" + kElement + "\n" +
         std::string(design.trailer);
}

std::string ScopedRenameModule(bool assigned) {
  RenameDesign design{
      "package pk;\n"
      "  typedef int row_t [3];\n"
      "endpackage\n"
      "typedef pk::row_t ugrid_t;\n",
      "  typedef pk::row_t grid_t;\n",
      {},
      {},
      "module",
      {},
      {}};
  for (std::string_view pattern : kScopedRenames)
    design.patterns.emplace_back(pattern);
  return RenameDesignSource(design, assigned);
}

TEST(SubarrayDefaultPlacement, ARenamedPackageSubarrayTypeFillsItsSubarray) {
  for (bool assigned : {false, true}) {
    SimFixture f;
    const std::string kSrc = ScopedRenameModule(assigned);
    EXPECT_EQ(RunCapture(kSrc, f),
              "1 2 3 4 5 6\n1 2 3 7 8 9\n1 2 3 4 5 6\n1 2 3 7 8 9\n"
              "1 2 3 4 5 6\n")
        << kSrc;
    EXPECT_FALSE(f.has_errors) << kSrc;
  }
}

constexpr std::string_view kBasePackage =
    "package base;\n"
    "  localparam int len = 3;\n"
    "  typedef int len_t;\n"
    "  typedef int row_t [3];\n"
    "endpackage\n";

constexpr std::string_view kImportingPackages =
    "package other;\n"
    "  typedef int row_t [2];\n"
    "endpackage\n"
    "package aux;\n"
    "  localparam int unused = 0;\n"
    "endpackage\n"
    "package pkw;\n"
    "  import aux::*;\n"
    "  import base::*;\n"
    "  typedef row_t grid_t;\n"
    "endpackage\n"
    "package pke;\n"
    "  import base::len_t;\n"
    "  import base::row_t;\n"
    "  typedef row_t grid_t;\n"
    "endpackage\n"
    "package pkx;\n"
    "  import other::*;\n"
    "  import base::row_t;\n"
    "  typedef row_t grid_t;\n"
    "endpackage\n";

RenameDesign KeyAndPrefixDesign(const std::string& header,
                                const std::string& items,
                                const std::vector<std::string_view>& types,
                                std::string_view element) {
  RenameDesign design{header, items, {}, {}, element, {}, {}};
  for (std::string_view type : types) {
    const std::string kType(type);
    design.patterns.push_back("'{0: r, " + kType + ": row, default: 0}");
    design.patterns.push_back("'{0: r, default: " + kType + "'{7, 8, 9}}");
    design.expected += "1 2 3 4 5 6\n1 2 3 7 8 9\n";
  }
  return design;
}

std::vector<RenameDesign> ImportedRenameDesigns() {
  const std::string kBase(kBasePackage);
  const std::string kPackages = kBase + std::string(kImportingPackages);
  const std::vector<std::string_view> kPackageTypes = {
      "pkw::grid_t", "pke::grid_t", "pkx::grid_t"};
  std::vector<RenameDesign> designs = {
      KeyAndPrefixDesign(kPackages, "", kPackageTypes, "module"),
      KeyAndPrefixDesign(kPackages, "  typedef int row_t [2];\n", kPackageTypes,
                         "module"),
      KeyAndPrefixDesign(kBase + "import base::*;\ntypedef row_t ugrid_t;\n",
                         "", {"ugrid_t", "$unit::ugrid_t", "row_t"}, "module"),
      KeyAndPrefixDesign(kBase + "import base::*;\ntypedef row_t ugrid_t;\n",
                         "  typedef int row_t [2];\n",
                         {"ugrid_t", "$unit::ugrid_t"}, "module"),
      KeyAndPrefixDesign(kBase, "  import base::*;\n  typedef row_t mgrid_t;\n",
                         {"mgrid_t", "row_t"}, "module"),
      KeyAndPrefixDesign(kBase, "  typedef row_t hgrid_t;\n",
                         {"hgrid_t", "row_t"}, "module"),
      KeyAndPrefixDesign(kBase, "  import base::*;\n  typedef row_t pgrid_t;\n",
                         {"pgrid_t", "row_t"}, "program"),
      KeyAndPrefixDesign(kBase, "  import base::*;\n  typedef row_t igrid_t;\n",
                         {"igrid_t", "row_t"}, "interface"),
  };
  designs[5].ports = " import base::*; ()";
  constexpr std::string_view kTop = "module top;\n  t i();\nendmodule\n";
  designs[6].trailer = kTop;
  designs[7].trailer = kTop;
  return designs;
}

TEST(SubarrayDefaultPlacement,
     ARenameOfAnImportedSubarrayTypeFillsItsSubarray) {
  for (const RenameDesign& design : ImportedRenameDesigns()) {
    for (bool assigned : {false, true}) {
      SimFixture f;
      const std::string kSrc = RenameDesignSource(design, assigned);
      EXPECT_EQ(RunCapture(kSrc, f), design.expected) << kSrc;
      EXPECT_FALSE(f.has_errors) << kSrc;
    }
  }
}

PlaceRun ImportingScopeRun(bool in_package) {
  const RenameDesign kDesign =
      KeyAndPrefixDesign({}, {}, {"row_t", "grid_t"}, {});
  const std::string kRead = in_package ? "pkw::" : "";
  std::string src = std::string(kBasePackage) +
                    (in_package ? "package pkw;\n" : "") +
                    "  import base::*;\n"
                    "  typedef row_t grid_t;\n"
                    "  localparam int r [3] = '{1, 2, 3};\n"
                    "  localparam int row [3] = '{4, 5, 6};\n";
  std::string reads;
  size_t index = 0;
  for (const std::string& pattern : kDesign.patterns) {
    const std::string kName = "a" + std::to_string(index++);
    src += std::format("  int {} [2][3] = {};\n", kName, pattern);
    reads += Display(kRead + kName, TwoByThreeLeaves());
  }
  src += in_package ? "endpackage\n" : "";
  return {src + "module t;\n  initial begin\n" + reads + "  end\nendmodule\n",
          kDesign.expected};
}

TEST(SubarrayDefaultPlacement,
     AnImportedSubarrayTypeFillsItsSubarrayInTheImportingScope) {
  for (bool in_package : {true, false}) {
    SimFixture f;
    const PlaceRun kRun = ImportingScopeRun(in_package);
    EXPECT_EQ(RunCapture(kRun.src, f), kRun.expected) << kRun.src;
    EXPECT_FALSE(f.has_errors) << kRun.src;
  }
}

struct LocalBody {
  std::string decls;
  std::string assigns;
  std::string displays;
};

constexpr std::string_view kLocalTypes =
    "typedef int row_t [3];\n"
    "typedef row_t grid_t;\n";

LocalBody NestedPatternBody(bool assigned, std::string_view qualifier,
                            std::string_view types) {
  const RenameDesign kDesign =
      KeyAndPrefixDesign({}, {}, {"row_t", "grid_t"}, {});
  LocalBody body{std::string(types), {}, {}};
  size_t index = 0;
  for (const std::string& pattern : kDesign.patterns) {
    const std::string kName = "a" + std::to_string(index++);
    body.decls +=
        std::format("{}int {} [2][3]{};\n", qualifier, kName,
                    assigned ? std::string() : std::format(" = {}", pattern));
    if (assigned) body.assigns += std::format("{} = {};\n", kName, pattern);
    body.displays += Display(kName, TwoByThreeLeaves());
  }
  return body;
}

constexpr std::string_view kRowParams =
    "localparam int r [3] = '{1, 2, 3};\n"
    "localparam int row [3] = '{4, 5, 6};\n";

std::string InModule(const std::string& items) {
  return "module t;\n" + std::string(kRowParams) + items + "endmodule\n";
}

std::vector<std::string> ScopeSources(bool assigned, std::string_view types,
                                      std::string_view outer) {
  const LocalBody kPlain = NestedPatternBody(assigned, "", types);
  const LocalBody kAuto = NestedPatternBody(assigned, "automatic ", types);
  const std::string kRun = kPlain.assigns + kPlain.displays;
  const std::string kOuter(outer);
  return {
      InModule(kOuter + "function automatic void f();\n" + kPlain.decls + kRun +
               "endfunction\ninitial f();\n"),
      InModule(kOuter + "task automatic tk();\n" + kPlain.decls + kRun +
               "endtask\ninitial tk();\n"),
      InModule(kOuter + "initial begin : b\n" + kAuto.decls + kAuto.assigns +
               kAuto.displays + "end\n"),
      InModule(kOuter + "if (1) begin : g\n" + kPlain.decls +
               "initial begin\n" + kRun + "end\nend\n"),
      InModule(kOuter + "for (genvar i = 0; i < 1; i++) begin : lg\n" +
               kPlain.decls + "initial begin\n" + kRun + "end\nend\n"),
      InModule(kOuter + "class M;\nfunction void show();\n" + kPlain.decls +
               kRun +
               "endfunction\nendclass\n"
               "initial begin\nautomatic M m = new;\nm.show();\nend\n"),
  };
}

constexpr std::string_view kModuleRow =
    "typedef int row_t [2];\n"
    "int mw [2][2] = '{row_t: '{8, 9}};\n";

std::vector<std::string> NestedScopeSources(bool assigned) {
  std::vector<std::string> sources;
  for (std::string_view outer : {std::string_view(), kModuleRow}) {
    for (const std::string& src : ScopeSources(assigned, kLocalTypes, outer))
      sources.push_back(src);
  }
  const LocalBody kPlain = NestedPatternBody(assigned, "", kLocalTypes);
  sources.push_back(
      InModule("class C;\n" + kPlain.decls + "function void show();\n" +
               kPlain.assigns + kPlain.displays +
               "endfunction\nendclass\n"
               "initial begin\nautomatic C c = new;\nc.show();\nend\n"));
  return sources;
}

constexpr std::string_view kNestedPrinted =
    "1 2 3 4 5 6\n1 2 3 7 8 9\n1 2 3 4 5 6\n1 2 3 7 8 9\n";

TEST(SubarrayDefaultPlacement, ANestedScopesSubarrayTypeFillsItsSubarray) {
  for (bool assigned : {false, true}) {
    for (const std::string& src : NestedScopeSources(assigned)) {
      SimFixture f;
      EXPECT_EQ(RunCapture(src, f), kNestedPrinted) << src;
      EXPECT_FALSE(f.has_errors) << src;
    }
  }
}

std::string CheckerSource(bool assigned, std::string_view types) {
  const LocalBody kBody = NestedPatternBody(assigned, "", types);
  const std::string kAssigns =
      assigned ? "always_comb begin\n" + kBody.assigns + "end\n" : "";
  return std::string(kRowParams) + "checker c;\n" + kBody.decls + kAssigns +
         "final begin\n" + kBody.displays +
         "end\nendchecker\nmodule t;\nc ci();\nendmodule\n";
}

TEST(SubarrayDefaultPlacement, ACheckersSubarrayTypeFillsItsSubarray) {
  for (bool assigned : {false, true}) {
    SimFixture f;
    const std::string kSrc = CheckerSource(assigned, kLocalTypes);
    EXPECT_EQ(RunCaptureThroughFinals(ElaborateSrc, kSrc, f), kNestedPrinted)
        << kSrc;
    EXPECT_FALSE(f.has_errors) << kSrc;
  }
}

constexpr std::string_view kRenamingPackage =
    "package pkr;\n"
    "  typedef int row_t [3];\n"
    "  typedef row_t grid_t;\n"
    "endpackage\n";

constexpr std::string_view kImportedTypes[] = {
    "import base::*;\ntypedef row_t grid_t;\n",
    "import base::row_t;\ntypedef row_t grid_t;\n",
    "import pkr::*;\n",
    "import base::len;\nimport base::row_t;\nimport pke::grid_t;\n",
};

std::string WithPackages(std::string_view src) {
  return std::format("{}{}{}{}", kBasePackage, kImportingPackages,
                     kRenamingPackage, src);
}

std::vector<std::string> ImportingScopeSources(bool assigned) {
  std::vector<std::string> sources;
  for (std::string_view types : kImportedTypes) {
    for (std::string_view outer : {std::string_view(), kModuleRow}) {
      for (const std::string& src : ScopeSources(assigned, types, outer))
        sources.push_back(WithPackages(src));
    }
  }
  constexpr std::string_view kShadowed =
      "typedef int row_t [3];\n"
      "import other::*;\n"
      "typedef row_t grid_t;\n";
  for (const std::string& src : ScopeSources(assigned, kShadowed, {}))
    sources.push_back(WithPackages(src));
  return sources;
}

TEST(SubarrayDefaultPlacement,
     ANestedScopesImportedSubarrayTypeFillsItsSubarray) {
  for (bool assigned : {false, true}) {
    for (const std::string& src : ImportingScopeSources(assigned)) {
      SimFixture f;
      EXPECT_EQ(RunCapture(src, f), kNestedPrinted) << src;
      EXPECT_FALSE(f.has_errors) << src;
    }
  }
}

TEST(SubarrayDefaultPlacement, ACheckersImportedSubarrayTypeFillsItsSubarray) {
  for (std::string_view types : kImportedTypes) {
    for (bool assigned : {false, true}) {
      SimFixture f;
      const std::string kSrc = WithPackages(CheckerSource(assigned, types));
      EXPECT_EQ(RunCaptureThroughFinals(ElaborateSrc, kSrc, f), kNestedPrinted)
          << kSrc;
      EXPECT_FALSE(f.has_errors) << kSrc;
    }
  }
}

struct ShortPattern {
  std::string_view declared;
  std::string_view assigned;
  int items;
  int size;
};

TEST(SubarrayDefaultPlacement, APatternThatLeavesAnElementOutIsReported) {
  constexpr ShortPattern kShort[] = {
      {.declared = "int a [3];",
       .assigned = "a = '{1, 2};",
       .items = 2,
       .size = 3},
      {.declared = "int m [2][2];",
       .assigned = "m = '{'{1}, '{2, 3}};",
       .items = 1,
       .size = 2},
      {.declared = "int c [2][1][1];",
       .assigned = "c = '{'{'{1}}};",
       .items = 1,
       .size = 2},
      {.declared = "int q [2][$];",
       .assigned = "q = '{'{1, 2}};",
       .items = 1,
       .size = 2},
  };
  for (const ShortPattern& pattern : kShort) {
    SCOPED_TRACE(pattern.assigned);
    SimFixture f;
    RunCapture(std::format("module t;\n  {}\n  initial {}\nendmodule\n",
                           pattern.declared, pattern.assigned),
               f);
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        std::format("assignment pattern has {} elements, but array dimension "
                    "requires {}",
                    pattern.items, pattern.size),
        3, "10.9.1"));
  }
}

}  // namespace
