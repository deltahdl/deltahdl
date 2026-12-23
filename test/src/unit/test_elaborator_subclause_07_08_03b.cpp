#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>

#include "common/diagnostic.h"
#include "fixture_elaborator.h"
#include "helpers_diagnostic_view.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string ProceduralPlacesSource(const std::string& key) {
  const std::string kSel = "data[" + key + "]";
  return "class Foo; int id; endclass\n"
         "module top;\n"
         "  int data[Foo];\n"
         "  Foo o;\n"
         "  function void f(); " +
         kSel +
         " = 1; endfunction\n"
         "  task t(); " +
         kSel +
         " = 2; endtask\n"
         "  if (1) begin : g1\n"
         "    initial " +
         kSel +
         " = 3;\n"
         "  end\n"
         "  if (0) begin : g2\n"
         "  end else begin : g3\n"
         "    initial " +
         kSel +
         " = 4;\n"
         "  end\n"
         "  for (genvar i = 0; i < 1; i++) begin : g4\n"
         "    initial " +
         kSel +
         " = 5;\n"
         "  end\n"
         "  case (1)\n"
         "    1: begin : g5\n"
         "      initial " +
         kSel +
         " = 6;\n"
         "    end\n"
         "  endcase\n"
         "endmodule\n";
}

TEST(ClassIndexAssocArrayElaboration,
     AKeyInASubroutineOrInAProceduralBlockOfAGenerateBlockIsChecked) {
  ElabFixture f;
  const std::string kSrc = ProceduralPlacesSource("7");
  ElaborateSrc(kSrc, f);
  for (const char* where :
       {"] = 1", "] = 2", "] = 3", "] = 4", "] = 5", "] = 6"}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "class-indexed associative array 'data' shall "
                              "be indexed by an object of class 'Foo'",
                              LineHolding(kSrc, where), "7.8.3"))
        << where;
  }
  for (const char* key : {"o", "null"}) {
    ElabFixture accepted;
    auto* design = ElaborateSrc(ProceduralPlacesSource(key), accepted);
    ASSERT_NE(design, nullptr) << key;
    EXPECT_FALSE(accepted.diag.HasErrors()) << key;
  }
}

std::string ContinuousPlacesSource(const std::string& key) {
  const std::string kSel = "data[" + key + "]";
  return "class Foo; int id; endclass\n"
         "module top;\n"
         "  int data[Foo];\n"
         "  Foo o;\n"
         "  wire [31:0] w0, w1, w2, w3, w4;\n"
         "  assign w0 = " +
         kSel +
         ";\n"
         "  wire [31:0] nw = " +
         kSel +
         ";\n"
         "  if (1) begin : g1\n"
         "    assign w1 = " +
         kSel +
         ";\n"
         "  end\n"
         "  if (0) begin : g2\n"
         "  end else begin : g3\n"
         "    assign w2 = " +
         kSel +
         ";\n"
         "  end\n"
         "  for (genvar i = 0; i < 1; i++) begin : g4\n"
         "    assign w3 = " +
         kSel +
         ";\n"
         "  end\n"
         "  case (1)\n"
         "    1: begin : g5\n"
         "      assign w4 = " +
         kSel +
         ";\n"
         "    end\n"
         "  endcase\n"
         "endmodule\n";
}

size_t ReportsUnder(const DiagnosticView& diags, std::string_view subclause) {
  return diags.Count(
      [&](const Diagnostic& diag) { return diag.subclause == subclause; });
}

TEST(
    ClassIndexAssocArrayElaboration,
    AKeyInAContinuousAssignmentIsCheckedBesideTheReportOfReadingAnElementThere) {
  constexpr const char* kSites[] = {"w0 = data", "nw = data", "w1 = data",
                                    "w2 = data", "w3 = data", "w4 = data"};
  ElabFixture f;
  const std::string kSrc = ContinuousPlacesSource("7");
  ElaborateSrc(kSrc, f);
  for (const char* where : kSites) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "class-indexed associative array 'data' shall "
                              "be indexed by an object of class 'Foo'",
                              LineHolding(kSrc, where), "7.8.3"))
        << where;
  }
  for (const char* key : {"o", "null"}) {
    ElabFixture accepted;
    const std::string kAccepted = ContinuousPlacesSource(key);
    ElaborateSrc(kAccepted, accepted);
    const auto& diags = accepted.diag.Diagnostics();
    EXPECT_EQ(ReportsUnder(diags, "7.8.3"), 0u) << key;
    for (const char* where : kSites) {
      EXPECT_TRUE(ReportedError(diags,
                                "element of dynamically sized array "
                                "referenced outside a procedural block",
                                LineHolding(kAccepted, where), "6.21"))
          << key << " " << where;
    }
  }
}

std::string StatementPlacesSource(const std::string& key) {
  const std::string kSel = "data[" + key + "]";
  return "class Foo; int id; endclass\n"
         "module top;\n"
         "  int data[Foo];\n"
         "  Foo o;\n"
         "  int q[$];\n"
         "  int n;\n"
         "  function int f(int a); return " +
         kSel +
         "; endfunction\n"
         "  initial begin\n"
         "    automatic int x = " +
         kSel +
         ";\n"
         "    $display(" +
         kSel +
         ");\n"
         "    void'(f(" +
         kSel +
         "));\n"
         "    q.push_back(" +
         kSel +
         ");\n"
         "    case (" +
         kSel +
         ") default: ; endcase\n"
         "    case (n) " +
         kSel +
         ": ; default: ; endcase\n"
         "    for (int i = 0; i < " +
         kSel +
         "; i++) ;\n"
         "    assert (" +
         kSel +
         " == 0);\n"
         "    repeat (" +
         kSel +
         ") ;\n"
         "    wait (" +
         kSel +
         " == 0);\n"
         "    #(" +
         kSel +
         ");\n"
         "    @(" +
         kSel +
         ");\n"
         "    q = q.find(e) with (e == " +
         kSel +
         ");\n"
         "    n = n ? " +
         kSel +
         " : 0;\n"
         "  end\n"
         "endmodule\n";
}

TEST(ClassIndexAssocArrayElaboration,
     AKeyInAnyExpressionAStatementHoldsIsChecked) {
  ElabFixture f;
  const std::string kSrc = StatementPlacesSource("7");
  ElaborateSrc(kSrc, f);
  for (const char* where :
       {"return data", "x = data", "$display(data", "f(data", "push_back(data",
        "case (data", "data[7]:", "i < data", "assert (data", "repeat (data",
        "wait (data", "#(data", "@(data", "e == data", "n ? data"}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "class-indexed associative array 'data' shall "
                              "be indexed by an object of class 'Foo'",
                              LineHolding(kSrc, where), "7.8.3"))
        << where;
  }
  for (const char* key : {"o", "null"}) {
    ElabFixture accepted;
    auto* design = ElaborateSrc(StatementPlacesSource(key), accepted);
    ASSERT_NE(design, nullptr) << key;
    EXPECT_FALSE(accepted.diag.HasErrors()) << key;
  }
}

std::string InterfaceAndProgramSource(const std::string& key) {
  return "class Foo; int id; endclass\n"
         "interface ifc;\n"
         "  int data[Foo]; Foo o;\n"
         "  initial data[" +
         key +
         "] = 1;\n"
         "endinterface\n"
         "program prg;\n"
         "  int data[Foo]; Foo o;\n"
         "  initial data[" +
         key +
         "] = 2;\n"
         "endprogram\n"
         "module top;\n"
         "  ifc i();\n"
         "  prg p();\n"
         "endmodule\n";
}

TEST(ClassIndexAssocArrayElaboration, AKeyInAnInterfaceOrAProgramIsChecked) {
  ElabFixture f;
  const std::string kSrc = InterfaceAndProgramSource("7");
  ElaborateSrc(kSrc, f);
  for (const char* where : {"] = 1", "] = 2"}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "class-indexed associative array 'data' shall "
                              "be indexed by an object of class 'Foo'",
                              LineHolding(kSrc, where), "7.8.3"))
        << where;
  }
  for (const char* key : {"o", "null"}) {
    ElabFixture accepted;
    auto* design = ElaborateSrc(InterfaceAndProgramSource(key), accepted);
    ASSERT_NE(design, nullptr) << key;
    EXPECT_FALSE(accepted.diag.HasErrors()) << key;
  }
}

std::string AssertionPlacesSource(const std::string& key) {
  const std::string kSel = "data[" + key + "]";
  return "class Foo; int id; endclass\n"
         "module top;\n"
         "  int data[Foo];\n"
         "  Foo o;\n"
         "  logic clk;\n"
         "  int n;\n"
         "  assert #0 (" +
         kSel +
         " == 0);\n"
         "  assert property (@(posedge clk) " +
         kSel +
         " == 1);\n"
         "  cover property (@(posedge clk) " +
         kSel +
         " == 2);\n"
         "  property p1; @(posedge clk) " +
         kSel +
         " == 3; endproperty\n"
         "  sequence s1; " +
         kSel +
         " == 4; endsequence\n"
         "  sequence s2; data[o] == 5 or " +
         kSel +
         " == 6; endsequence\n"
         "  assume property (@(posedge clk) " +
         kSel +
         " == 7);\n"
         "  covergroup cg @(posedge clk); coverpoint " +
         kSel +
         "; endgroup\n"
         "  covergroup cg2 @(posedge clk);\n"
         "    option.per_instance = 1;\n"
         "    cp: coverpoint n iff (" +
         kSel +
         " == 0);\n"
         "  endgroup\n"
         "  let l1 = " +
         kSel +
         ";\n"
         "  assert property (@(posedge clk) clk |-> " +
         kSel +
         " == 8);\n"
         "  cover sequence (@(posedge clk) clk ##1 " +
         kSel +
         " == 9);\n"
         "  property p2; @(posedge clk) clk |=> " +
         kSel +
         " == 10; endproperty\n"
         "  assert property (@(posedge clk) disable iff (" +
         kSel +
         " == 0) clk);\n"
         "  property p3; @(posedge clk) disable iff (" +
         kSel +
         " == 0) clk; endproperty\n"
         "  always @(posedge clk) assert property (clk |-> " +
         kSel +
         " == 11);\n"
         "endmodule\n";
}

TEST(ClassIndexAssocArrayElaboration,
     AKeyInAnAssertionAPropertyASequenceACovergroupOrALetIsChecked) {
  ElabFixture f;
  const std::string kSrc = AssertionPlacesSource("7");
  ElaborateSrc(kSrc, f);
  for (const char* where :
       {"assert #0", "assert property", "cover property", "property p1",
        "sequence s1", "sequence s2", "assume property", "coverpoint data",
        "iff (data", "let l1", "clk |-> data", "cover sequence", "property p2",
        "disable iff (data", "property p3", "always @"}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "class-indexed associative array 'data' shall "
                              "be indexed by an object of class 'Foo'",
                              LineHolding(kSrc, where), "7.8.3"))
        << where;
  }
  for (const char* key : {"o", "null"}) {
    ElabFixture accepted;
    auto* design = ElaborateSrc(AssertionPlacesSource(key), accepted);
    ASSERT_NE(design, nullptr) << key;
    EXPECT_FALSE(accepted.diag.HasErrors()) << key;
  }
}

std::string CheckerSource(const std::string& key) {
  return "class Foo; int id; endclass\n"
         "checker chk;\n"
         "  int data[Foo];\n"
         "  Foo o;\n"
         "  initial a1: assert (data[" +
         key +
         "] == 0);\n"
         "endchecker\n";
}

TEST(ClassIndexAssocArrayElaboration, AKeyInACheckerIsChecked) {
  ElabFixture f;
  ElaborateSrc(CheckerSource("7"), f, "chk");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class-indexed associative array 'data' shall be "
                            "indexed by an object of class 'Foo'",
                            5, "7.8.3"));
  for (const char* key : {"o", "null"}) {
    ElabFixture accepted;
    auto* design = ElaborateSrc(CheckerSource(key), accepted, "chk");
    ASSERT_NE(design, nullptr) << key;
    EXPECT_FALSE(accepted.diag.HasErrors()) << key;
  }
}

std::string LocalsSource(const std::string& local_class,
                         const std::string& module_class) {
  return "class Foo; int id; endclass\n"
         "class Bar; int x; endclass\n"
         "module top;\n"
         "  int data[Foo];\n"
         "  " +
         module_class +
         " k;\n"
         "  function void f(" +
         local_class +
         " a); data[a] = 1; endfunction\n"
         "  task t(input " +
         local_class +
         " a); data[a] = 2; endtask\n"
         "  initial begin\n"
         "    int ld[Foo];\n"
         "    struct { int m[Foo]; } ls;\n"
         "    " +
         local_class +
         " k;\n"
         "    ld[k] = 3;\n"
         "    ls.m[k] = 4;\n"
         "    data[k] = 5;\n"
         "    for (" +
         local_class +
         " i = null; i != null;) data[i] = 6;\n"
         "  end\n"
         "endmodule\n";
}

TEST(ClassIndexAssocArrayElaboration,
     AKeyOrAnArrayDeclaredInABlockATaskOrAFunctionIsTypedByThatDeclaration) {
  ElabFixture f;
  const std::string kSrc = LocalsSource("Bar", "Foo");
  ElaborateSrc(kSrc, f);
  const std::pair<const char*, const char*> kSites[] = {
      {"data", "] = 1"}, {"data", "] = 2"}, {"ld", "] = 3"},
      {"m", "] = 4"},    {"data", "] = 5"}, {"data", "] = 6"}};
  for (const auto& [kArray, kWhere] : kSites) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        std::string("class-indexed associative array '") + kArray +
            "' shall be indexed by an object of class 'Foo'",
        LineHolding(kSrc, kWhere), "7.8.3"))
        << kWhere;
  }
  ElabFixture accepted;
  auto* design = ElaborateSrc(LocalsSource("Foo", "Bar"), accepted);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(accepted.diag.HasErrors());
}

std::string TypedefArraySource(const std::string& key,
                               const std::string& package_key) {
  return "class Foo; int id; endclass\n"
         "class Sub extends Foo; endclass\n"
         "class Bar; int x; endclass\n"
         "typedef int by_foo_t[Foo];\n"
         "typedef by_foo_t again_t;\n"
         "package pm;\n"
         "  class PF; int id; endclass\n"
         "  typedef int map_t[PF];\n"
         "endpackage\n"
         "module top;\n"
         "  by_foo_t td;\n"
         "  again_t ta;\n"
         "  struct { by_foo_t m; } st;\n"
         "  pm::map_t pd;\n"
         "  Foo o; Sub d; Bar b; pm::PF pf;\n"
         "  initial begin\n"
         "    automatic by_foo_t lt;\n"
         "    td[" +
         key +
         "] = 1;\n"
         "    ta[" +
         key +
         "] = 2;\n"
         "    st.m[" +
         key +
         "] = 3;\n"
         "    lt[" +
         key +
         "] = 4;\n"
         "    pd[" +
         package_key +
         "] = 5;\n"
         "  end\n"
         "endmodule\n";
}

TEST(ClassIndexAssocArrayElaboration,
     AnArrayDeclaredThroughATypedefOfAClassIndexedArrayTakesOnlyItsClass) {
  for (const char* key : {"b", "7"}) {
    ElabFixture f;
    const std::string kSrc = TypedefArraySource(key, key);
    ElaborateSrc(kSrc, f);
    const std::tuple<const char*, const char*, const char*> kSites[] = {
        {"td", "Foo", "] = 1"},
        {"ta", "Foo", "] = 2"},
        {"m", "Foo", "] = 3"},
        {"lt", "Foo", "] = 4"},
        {"pd", "PF", "] = 5"}};
    for (const auto& [kArray, kCls, kWhere] : kSites) {
      EXPECT_TRUE(ReportedError(
          f.diag.Diagnostics(),
          std::string("class-indexed associative array '") + kArray +
              "' shall be indexed by an object of class '" + kCls + "'",
          LineHolding(kSrc, kWhere), "7.8.3"))
          << key << " " << kWhere;
    }
  }
  const std::pair<const char*, const char*> kAccepted[] = {
      {"o", "pf"}, {"d", "null"}, {"null", "pf"}};
  for (const auto& [kKey, kPackageKey] : kAccepted) {
    ElabFixture f;
    auto* design = ElaborateSrc(TypedefArraySource(kKey, kPackageKey), f);
    ASSERT_NE(design, nullptr) << kKey;
    EXPECT_FALSE(f.diag.HasErrors()) << kKey;
  }
}

std::string OtherScopesSource(const std::string& key_type,
                              const std::string& literal) {
  return "package p;\n"
         "  class Foo; int id; endclass\n"
         "  class Sub extends Foo; endclass\n"
         "  class Bar; int x; endclass\n"
         "  int data[Foo];\n"
         "  " +
         key_type +
         " pk;\n"
         "  function void f(" +
         key_type +
         " a);\n"
         "    data[a] = 1;\n"
         "    data[" +
         literal +
         "] = 2;\n"
         "  endfunction\n"
         "  task t();\n"
         "    " +
         key_type +
         " lk;\n"
         "    data[lk] = 3;\n"
         "    data[pk] = 4;\n"
         "  endtask\n"
         "  class QC;\n"
         "    int data[Foo];\n"
         "    " +
         key_type +
         " qk;\n"
         "    function void g(); data[qk] = 5; endfunction\n"
         "  endclass\n"
         "endpackage\n"
         "import p::*;\n"
         "int udata[Foo];\n" +
         key_type +
         " uk;\n"
         "function void uf();\n"
         "  udata[uk] = 6;\n"
         "  udata[" +
         literal +
         "] = 7;\n"
         "endfunction\n"
         "class C;\n"
         "  int data[Foo];\n"
         "  " +
         key_type +
         " ck;\n"
         "  function void g(" +
         key_type +
         " a);\n"
         "    " +
         key_type +
         " lk;\n"
         "    data[ck] = 8;\n"
         "    data[a] = 9;\n"
         "    data[lk] = 10;\n"
         "    data[" +
         literal +
         "] = 11;\n"
         "  endfunction\n"
         "  class N;\n"
         "    int data[Foo];\n"
         "    " +
         key_type +
         " nk;\n"
         "    function void g(); data[nk] = 14; endfunction\n"
         "  endclass\n"
         "endclass\n"
         "class D extends C;\n"
         "  task h(); data[ck] = 12; endtask\n"
         "endclass\n"
         "module top;\n"
         "  class MC;\n"
         "    int data[Foo];\n"
         "    " +
         key_type +
         " mk;\n"
         "    function void g(); data[mk] = 13; endfunction\n"
         "  endclass\n"
         "endmodule\n";
}

TEST(ClassIndexAssocArrayElaboration,
     AClassIndexedArrayOfAPackageAClassOrTheCompilationUnitIsChecked) {
  for (const char* key_type : {"Bar", "int", "string"}) {
    ElabFixture f;
    const std::string kSrc = OtherScopesSource(key_type, "7");
    ElaborateSrc(kSrc, f);
    for (int site = 1; site <= 14; ++site) {
      const std::string kWhere = "] = " + std::to_string(site) + ";";
      const char* array = site == 6 || site == 7 ? "udata" : "data";
      EXPECT_TRUE(ReportedError(
          f.diag.Diagnostics(),
          std::string("class-indexed associative array '") + array +
              "' shall be indexed by an object of class 'Foo'",
          LineHolding(kSrc, kWhere), "7.8.3"))
          << key_type << " " << kWhere;
    }
  }
  for (const char* key_type : {"Foo", "Sub"}) {
    ElabFixture accepted;
    auto* design = ElaborateSrc(OtherScopesSource(key_type, "null"), accepted);
    ASSERT_NE(design, nullptr) << key_type;
    EXPECT_FALSE(accepted.diag.HasErrors()) << key_type;
  }
}

std::string InitializerPlacesSource(const std::string& key_type) {
  return "package p;\n"
         "  class Foo; int id; endclass\n"
         "  class Sub extends Foo; endclass\n"
         "  class Bar; int x; endclass\n"
         "  int data[Foo];\n"
         "  " +
         key_type +
         " pk;\n"
         "  int pv = data[pk];\n"
         "endpackage\n"
         "import p::*;\n"
         "int udata[Foo];\n" +
         key_type +
         " uk;\n"
         "int uv = udata[uk];\n"
         "class C;\n"
         "  int data[Foo];\n"
         "  " +
         key_type +
         " ck;\n"
         "  int cv = data[ck];\n"
         "endclass\n"
         "module top;\n"
         "endmodule\n";
}

TEST(ClassIndexAssocArrayElaboration,
     AKeyInAnInitializerOfAPackageTheCompilationUnitOrAClassIsChecked) {
  constexpr const char* kSites[] = {"int pv = ", "int uv = ", "int cv = "};
  for (const char* key_type : {"Bar", "int", "string"}) {
    ElabFixture f;
    const std::string kSrc = InitializerPlacesSource(key_type);
    ElaborateSrc(kSrc, f);
    for (const char* where : kSites) {
      const char* array =
          std::string_view(where) == "int uv = " ? "udata" : "data";
      EXPECT_TRUE(ReportedError(
          f.diag.Diagnostics(),
          std::string("class-indexed associative array '") + array +
              "' shall be indexed by an object of class 'Foo'",
          LineHolding(kSrc, where), "7.8.3"))
          << key_type << " " << where;
    }
  }
}

struct ReachKeys {
  const char* key;
  const char* package_key;
  const char* hierarchical_key;
};

std::string ReachSource(const ReachKeys& keys) {
  const std::string kKey = keys.key;
  return "package p;\n"
         "  class Foo; int id; endclass\n"
         "  class Sub extends Foo; endclass\n"
         "  class Bar; int x; endclass\n"
         "  int data[Foo];\n"
         "  Bar pb;\n"
         "  Foo po;\n"
         "endpackage\n"
         "import p::*;\n"
         "class H;\n"
         "  int data[Foo];\n"
         "endclass\n"
         "module child;\n"
         "  int data[Foo];\n"
         "  Bar cb;\n"
         "  Sub cs;\n"
         "endmodule\n"
         "module user;\n"
         "  import p::*;\n"
         "  Bar b;\n"
         "  Foo o;\n"
         "  initial data[" +
         kKey +
         "] = 5;  // @05\n"
         "endmodule\n"
         "module top;\n"
         "  H h;\n"
         "  Bar b;\n"
         "  Foo o;\n"
         "  child c();\n"
         "  user u();\n"
         "  int data[Foo];\n"
         "  initial begin\n"
         "    p::data[" +
         kKey +
         "] = 1;  // @01\n"
         "    h.data[" +
         kKey +
         "] = 2;  // @02\n"
         "    c.data[" +
         kKey +
         "] = 3;  // @03\n"
         "    top.data[" +
         kKey +
         "] = 4;  // @04\n"
         "    data[" +
         keys.package_key +
         "] = 6;  // @06\n"
         "    data[" +
         keys.hierarchical_key +
         "] = 7;  // @07\n"
         "  end\n"
         "endmodule\n";
}

TEST(ClassIndexAssocArrayElaboration,
     AnArrayOrAKeyReachedThroughAPackageAHandleOrAHierarchicalNameIsChecked) {
  for (const ReachKeys& keys :
       {ReachKeys{"b", "p::pb", "c.cb"}, ReachKeys{"7", "p::pb", "c.cb"}}) {
    ElabFixture f;
    const std::string kSrc = ReachSource(keys);
    ElaborateSrc(kSrc, f);
    for (const char* where : {"// @01", "// @02", "// @03", "// @04", "// @05",
                              "// @06", "// @07"}) {
      EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                                "class-indexed associative array 'data' shall "
                                "be indexed by an object of class 'Foo'",
                                LineHolding(kSrc, where), "7.8.3"))
          << keys.key << " " << where;
    }
  }
  for (const ReachKeys& keys :
       {ReachKeys{"o", "p::po", "c.cs"}, ReachKeys{"null", "p::po", "c.cs"}}) {
    ElabFixture accepted;
    auto* design = ElaborateSrc(ReachSource(keys), accepted);
    ASSERT_NE(design, nullptr) << keys.key;
    EXPECT_FALSE(accepted.diag.HasErrors()) << keys.key;
  }
}

std::string ArrayKeySource(bool arrays) {
  auto key = [arrays](const char* array, const char* handle) {
    return std::string(arrays ? array : handle);
  };
  return "class Foo; int id; endclass\n"
         "typedef Foo foos_t[2];\n"
         "package p;\n"
         "  class PF; int id; endclass\n"
         "  typedef PF pfs_t[2];\n"
         "  int data[PF];\n"
         "  PF pa[2];\n"
         "  pfs_t pt;\n"
         "  PF ph;\n"
         "  function void f(); data[" +
         key("pa", "ph") +
         "] = 1; endfunction\n"
         "endpackage\n"
         "class C;\n"
         "  int data[Foo];\n"
         "  Foo ca[2];\n"
         "  foos_t ct;\n"
         "  Foo ch;\n"
         "  function void g();\n"
         "    data[" +
         key("ca", "ch") +
         "] = 2;\n"
         "    data[" +
         key("ct", "ch") +
         "] = 3;\n"
         "  endfunction\n"
         "endclass\n"
         "module top;\n"
         "  int data[Foo];\n"
         "  Foo ma[2];\n"
         "  foos_t mt;\n"
         "  Foo mh;\n"
         "  initial begin\n"
         "    Foo la[2];\n"
         "    foos_t lt;\n"
         "    Foo lh;\n"
         "    data[" +
         key("ma", "mh") +
         "] = 4;\n"
         "    data[" +
         key("mt", "mh") +
         "] = 5;\n"
         "    data[" +
         key("la", "lh") +
         "] = 6;\n"
         "    data[" +
         key("lt", "lh") +
         "] = 7;\n"
         "    p::data[" +
         key("p::pa", "p::ph") +
         "] = 8;\n"
         "    p::data[" +
         key("p::pt", "p::ph") +
         "] = 9;\n"
         "  end\n"
         "endmodule\n";
}

TEST(ClassIndexAssocArrayElaboration,
     AnUnpackedArrayOfHandlesIsNoObjectOfTheIndexClassWhereverItIsDeclared) {
  ElabFixture f;
  const std::string kSrc = ArrayKeySource(true);
  ElaborateSrc(kSrc, f);
  for (int site = 1; site <= 9; ++site) {
    const std::string kWhere = "] = " + std::to_string(site) + ";";
    const char* cls = site == 1 || site >= 8 ? "PF" : "Foo";
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              std::string("class-indexed associative array "
                                          "'data' shall be indexed by an "
                                          "object of class '") +
                                  cls + "'",
                              LineHolding(kSrc, kWhere), "7.8.3"))
        << kWhere;
  }
  ElabFixture accepted;
  ElaborateSrc(ArrayKeySource(false), accepted);
  EXPECT_EQ(ReportsUnder(accepted.diag.Diagnostics(), "7.8.3"), 0u);
}

std::string ImportedIndexClassSource(const std::string& key) {
  return "package p;\n"
         "  class Foo; int id; endclass\n"
         "endpackage\n"
         "package q;\n"
         "  class Foo; int x; endclass\n"
         "endpackage\n"
         "module top;\n"
         "  import p::*;\n"
         "  int data[Foo];\n"
         "  Foo k;\n"
         "  p::Foo pk;\n"
         "  q::Foo qk;\n"
         "  initial data[" +
         key +
         "] = 1;\n"
         "endmodule\n";
}

TEST(ClassIndexAssocArrayElaboration,
     AnIndexClassNamedThroughAWildcardImportIsThePackagesClassOfThatName) {
  ElabFixture f;
  const std::string kSrc = ImportedIndexClassSource("qk");
  ElaborateSrc(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class-indexed associative array 'data' shall be "
                            "indexed by an object of class 'Foo'",
                            LineHolding(kSrc, "] = 1;"), "7.8.3"));
  for (const char* key : {"k", "pk", "null"}) {
    ElabFixture accepted;
    ElaborateSrc(ImportedIndexClassSource(key), accepted);
    EXPECT_EQ(ReportsUnder(accepted.diag.Diagnostics(), "7.8.3"), 0u) << key;
  }
}

TEST(ClassIndexAssocArrayElaboration, ALiteralOfAnyOtherKindIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class Foo; endclass\n"
      "module top;\n"
      "  int data[Foo];\n"
      "  initial begin\n"
      "    data[1.5] = 1;\n"
      "    data[1ns] = 1;\n"
      "    data[\"k\"] = 1;\n"
      "    data['1] = 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "class-indexed associative array 'data' shall be indexed by "
                 "an object of class 'Foo' or a derived class",
                 {5, 6, 7, 8}, "7.8.3");
}

}  // namespace
