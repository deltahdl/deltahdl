#include <gtest/gtest.h>

#include <algorithm>
#include <format>
#include <initializer_list>
#include <string>
#include <string_view>
#include <unordered_set>

#include "elaborator/package_references.h"
#include "fixture_elaborator.h"
#include "fixture_parser.h"
#include "helpers_reported_error.h"

namespace {

constexpr std::string_view kDeclaring =
    "package p0; int x = 9; endpackage "
    "package p1; parameter int x = 3; typedef logic [4:0] xt; int xv = 1; "
    "function automatic int xf(int a); return a; endfunction "
    "class xc; int k = 5; endclass "
    "class xg #(type T = int, int N = 1); T v; endclass "
    "typedef enum {XA, XB} xe; "
    "function automatic real xr(input real d[]); return d[0]; endfunction "
    "sequence xs; 1; endsequence property xp; 1; endproperty "
    "event xev; task xk; endtask "
    "class xn; static function automatic real f(input real d[]); return d[0]; "
    "endfunction endclass "
    "sequence xsf(a); a; endsequence property xpf(p); p; endproperty "
    "checker xch(int a); endchecker endpackage\n";

std::string ImportThroughAnExport(std::string_view name,
                                  std::string_view items) {
  return std::format(
      "{}package p2; import p1::*; export p1::*;\n{}\nendpackage\n"
      "module top;\n  import p2::{};\nendmodule\n",
      kDeclaring, items, name);
}

struct Reference {
  std::string_view name;
  std::string_view items;
};

void ExpectHandedOn(std::initializer_list<Reference> references) {
  for (const Reference& reference : references) {
    SCOPED_TRACE(reference.items);
    EXPECT_TRUE(ElabOk(ImportThroughAnExport(reference.name, reference.items)));
  }
}

void ExpectNotHandedOn(std::initializer_list<Reference> references) {
  for (const Reference& reference : references) {
    SCOPED_TRACE(reference.items);
    const int kLine =
        6 + static_cast<int>(std::ranges::count(reference.items, '\n'));
    ElabFixture f;
    EXPECT_FALSE(
        ElabOk(ImportThroughAnExport(reference.name, reference.items), f));
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        std::format("explicit import of 'p2::{}', which package 'p2' neither "
                    "declares nor exports",
                    reference.name),
        kLine, "26.3"));
  }
}

void ExpectXNotHandedOn(std::initializer_list<std::string_view> packages) {
  for (const std::string_view kItems : packages) {
    ExpectNotHandedOn({{"x", kItems}});
  }
}

TEST(PackageExport, NamesInDeclarationsAreHandedOn) {
  ExpectHandedOn({
      {"x", "int q = x;"},
      {"x", "logic [x:0] q;"},
      {"x", "int q[x];"},
      {"xt", "int q[xt];"},
      {"xt", "typedef enum xt {QA} q;"},
      {"x", "typedef enum logic [x:0] {QA} q;"},
      {"x", "typedef enum {QA = x} q;"},
      {"xt", "typedef struct {xt a;} q;"},
      {"x", "typedef struct {int a = x;} q;"},
      {"xr", "nettype real q with xr;"},
      {"x", "(* k = x *) int q;"},
      {"xg", "xg #(int) q;"},
  });
}

TEST(PackageExport, NamesInSubroutinesAreHandedOn) {
  ExpectHandedOn({
      {"x", "function automatic int f(int a[x]); return 0; endfunction"},
      {"xv", "function automatic int f(int a = xv); return a; endfunction"},
      {"xv",
       "function automatic int f(int a = xv, int xv = 1);"
       " return a + xv; endfunction"},
      {"xv",
       "function automatic int f(); var type(xv) a; return 0; endfunction"},
      {"xt", "function automatic int f(int a); return xt'(a); endfunction"},
      {"xf", "function automatic int f(); return xf(1); endfunction"},
      {"xk", "task t; xk; endtask"},
      {"xv",
       "function automatic int f(); int y = xv; begin int xv = 2; y = xv; end"
       " return y; endfunction"},
      {"xt", "function automatic int f(); xt xt = 1; return 1; endfunction"},
      {"x", "let q(a) = a + x;"},
  });
}

TEST(PackageExport, ANameReadAheadOfTheLocalThatHidesItIsHandedOn) {
  ExpectHandedOn({{"xv",
                   "function automatic int f(); int y = xv; int xv = 2;"
                   " return y + xv; endfunction"}});
}

TEST(PackageExport, NamesInClassesAreHandedOn) {
  ExpectHandedOn({
      {"xc", "class q extends xc; endclass"},
      {"xt",
       "class b #(type T = int); endclass class q extends b #(xt); endclass"},
      {"xt",
       "class o #(type T = int); class n; T v; endclass endclass"
       " class q extends o#(xt)::n; endclass"},
      {"x",
       "class b; function new(int a); endfunction endclass"
       " class q extends b(x); endclass"},
      {"xt", "class q #(type T = xt); endclass"},
      {"xt", "class q #(xt N = 1); endclass"},
      {"x", "class q; rand int a; constraint c { a < x; } endclass"},
      {"x",
       "class q; rand int a[4]; constraint c { foreach (a[i]) a[i] < x; }"
       " endclass"},
      {"xt", "class q; class n; xt a; endclass endclass"},
      {"xv",
       "class c; endclass class q #(type T = c) extends T;"
       " function int f(); return xv; endfunction endclass"},
  });
}

TEST(PackageExport, InterfaceClassesAndValueArgumentsAreReferredTo) {
  auto r = Parse(
      "package p; import q::*; export q::*;\n"
      "  class b #(int N = 1); endclass\n"
      "  class c extends b #(value_ref); endclass\n"
      "  class d implements implemented_ref; endclass\n"
      "  interface class e extends extended_ref; endclass\n"
      "  class g implements scope_ref::i; endclass\n"
      "  class h extends base_scope_ref::i; endclass\n"
      "endpackage\n");
  ASSERT_NE(r.cu, nullptr);
  RecordPackageReferences(*r.cu);
  const std::unordered_set<std::string_view>& names =
      r.cu->packages[0]->names_referred_to;
  for (std::string_view name : {"value_ref", "implemented_ref", "extended_ref",
                                "scope_ref", "base_scope_ref"}) {
    EXPECT_TRUE(names.contains(name)) << name;
  }
  EXPECT_FALSE(names.contains("b"));
  EXPECT_FALSE(names.contains("i"));
}

TEST(PackageExport, APackageWithoutAnExportRecordsNoReferences) {
  auto r = Parse(
      "package p; import q::*; int v = x; endpackage\n"
      "package r; import q::*; export q::*; int v = x; endpackage\n");
  ASSERT_NE(r.cu, nullptr);
  RecordPackageReferences(*r.cu);
  EXPECT_TRUE(r.cu->packages[0]->names_referred_to.empty());
  EXPECT_TRUE(r.cu->packages[1]->names_referred_to.contains("x"));
}

TEST(PackageExport, NamesInInlineConstraintsAreHandedOn) {
  ExpectHandedOn({
      {"x",
       "function automatic int f(); int a;"
       " void'(std::randomize(a) with { a < x; }); return a; endfunction"},
      {"xv",
       "class c; rand int a; endclass function automatic int f(c h);"
       " return h.randomize() with { a < xv; }; endfunction"},
      {"xv",
       "class c; rand int a; int xv; endclass function automatic int f(c h);"
       " return h.randomize() with (a) { a < xv; }; endfunction"},
      {"xv",
       "class c; rand int a; int xv; endclass function automatic int f(c h);"
       " return h.randomize() with { a < local::xv; }; endfunction"},
      {"xv", R"(class c; rand int a[2]; int xv; endclass
               function automatic int f(c h); return h.randomize() with {
                 foreach (a[i]) a[i] < local::xv; }; endfunction)"},
      {"xv", R"(function automatic int f(); int a;
               void'(std::randomize(a) with { a < local::xv; }); return a;
               endfunction)"},
  });
}

TEST(PackageExport, NamesInInstancesWithSequencesForActualsAreHandedOn) {
  ExpectHandedOn({
      {"xsf", "sequence q; xsf(1 ##1 1) ##1 1; endsequence"},
      {"xs", "sequence q; xsf(xs ##1 1) ##1 1; endsequence"},
      {"xpf", "property q; xpf(1 |-> 1); endproperty"},
      {"xp", "property q; xpf(not xp); endproperty"},
  });
}

TEST(PackageExport, TheClassOfAResolutionFunctionIsHandedOn) {
  ExpectHandedOn({{"xn", "nettype real q with xn::f;"}});
}

TEST(PackageExport, NamesInAPatternGivenAsAnArgumentAreHandedOn) {
  ExpectHandedOn({{"x", R"(typedef struct {int a; int b;} s;
                          function automatic int f(s v); return v.a; endfunction
                          int q = f('{x, 2});)"}});
}

TEST(PackageExport, NamesInSequencesAndPropertiesAreHandedOn) {
  ExpectHandedOn({
      {"xv", "sequence q; xv ##1 1; endsequence"},
      {"x", "sequence q; 1 ##x 1; endsequence"},
      {"x", "sequence q; 1[*x]; endsequence"},
      {"xs", "sequence q; xs ##1 1; endsequence"},
      {"xev", "sequence q; @(xev) 1; endsequence"},
      {"xt", "sequence q; xt v; (1, v = 1) ##1 v; endsequence"},
      {"xk", "sequence q; (1, xk); endsequence"},
      {"xv", "property q; xv |-> 1; endproperty"},
      {"xp", "property q; xp; endproperty"},
      {"xs", "property q; xs |-> 1; endproperty"},
      {"x", "property q; case (1) x: 1; default: 0; endcase endproperty"},
      {"xt", "property q(xt a); a; endproperty"},
      {"xv", "property q(a = xv); a; endproperty"},
  });
}

TEST(PackageExport, NamesInCovergroupsAndCheckersAreHandedOn) {
  ExpectHandedOn({
      {"xv", "covergroup q; coverpoint xv; endgroup"},
      {"xev", "covergroup q @(xev); coverpoint 1; endgroup"},
      {"xk", "covergroup q @@(begin xk); coverpoint 1; endgroup"},
      {"x", "covergroup q(int a); coverpoint a { bins b = {[0:x]}; } endgroup"},
      {"x",
       "covergroup q(int a); coverpoint a"
       " { bins b = {[0:9]} with (item > x); } endgroup"},
      {"xt", "covergroup q(xt a); coverpoint a; endgroup"},
      {"x", "covergroup q(int a); option.at_least = x; coverpoint a; endgroup"},
      {"xv", "covergroup q(int a); coverpoint a; cross xv, a; endgroup"},
      {"x",
       "class q; int a; covergroup g; coverpoint a { bins b = {x}; } endgroup"
       " endclass"},
      {"xv", "checker q; assert property (@(posedge xv) 1); endchecker"},
      {"xt", "checker q(xt a); endchecker"},
      {"xch", "checker q; xch u(1); endchecker"},
  });
}

TEST(PackageExport, NamesInRandomSequencesAreHandedOn) {
  ExpectHandedOn({
      {"xt",
       "task t; randsequence(m) m: v; xt v: { return 1; }; endsequence"
       " endtask"},
      {"xt",
       "task t; randsequence(m) m: v(1); v(xt a): { $display(a); };"
       " endsequence endtask"},
      {"xv",
       "task t; randsequence(m) m: v(1) w; v(int xv): { $display(xv); };"
       " w: { $display(xv); }; endsequence endtask"},
      {"x",
       "task t; randsequence(m) m: v := x | v := 1; v: { ; }; endsequence"
       " endtask"},
  });
}

TEST(PackageExport, KeysThatNameNoMemberAreHandedOn) {
  ExpectHandedOn({
      {"x", "int q[4] = '{x: 1, default: 0};"},
      {"xt", "typedef struct {xt a; int b;} s; s q = '{xt: 1, default: 0};"},
  });
}

TEST(PackageExport, NamesOutsideAPatternsScopeAreHandedOn) {
  ExpectHandedOn({
      {"xv",
       "typedef union tagged {int A; int B;} u;"
       " function automatic int f(u v); case (v) matches"
       " tagged A .xv: return 1; default: return xv; endcase endfunction"},
      {"xv",
       "typedef union tagged {int A; int B;} u;"
       " function automatic int f(u v);"
       " if (v matches tagged A .xv) return 1; else return xv; endfunction"},
      {"xv",
       "typedef union tagged {int A; int B;} u;"
       " function automatic int f(u v);"
       " return v matches tagged A .xv ? 1 : xv; endfunction"},
  });
}

TEST(PackageExport, NamesASubroutineDeclaresAreNotHandedOn) {
  ExpectXNotHandedOn({
      "",
      "function automatic int f(int x); return x; endfunction",
      "function automatic int f(); int x = 1; return x; endfunction",
      "function automatic int f(); begin int x = 1; return x; end endfunction",
      R"(function automatic int f(); for (int x = 0; x < 2; x++) f = x;
         endfunction)",
      R"(function automatic int f(); int a[2]; foreach (a[x]) f = x;
         endfunction)",
      "function automatic int f(); typedef enum {x} e; return x; endfunction",
      R"(function automatic int f(); typedef int x; x v = 1; return v;
         endfunction)",
      "function automatic int f(); import p1::*; return x; endfunction",
      R"(function automatic int f(); int a[2]; return a.sum(x) with (x);
         endfunction)",
      "let s(x) = x + 1;",
  });
}

TEST(PackageExport, LabelsOfBlocksAreNotHandedOn) {
  ExpectXNotHandedOn({
      "task t; begin : x #1; disable x; end endtask",
      "task t; begin : x #1; end disable x; endtask",
      "task t; fork begin : x #1; disable x; end join endtask",
      "task t(int c); begin if (c) begin : x #1; end disable x; end endtask",
      "checker k; initial begin : x disable x; end endchecker",
  });
}

TEST(PackageExport, MembersOfClassesAndStructuresAreNotHandedOn) {
  ExpectXNotHandedOn({
      "class q; int x; function int f(); return x; endfunction endclass",
      R"(class b; int x; endclass class q extends b;
         function int f(); return x; endfunction endclass)",
      "class q #(int x = 1); int a = x; endclass",
      "class c; endclass class q #(type x = c) extends x; endclass",
      "class c; static int x; endclass int v = c::x;",
      "class c; typedef int x; endclass c::x v;",
      R"(class c; function int x(); return 1; endfunction endclass
         function automatic int f(c h); return h.x(); endfunction)",
      R"(class q; rand int a[4]; constraint c { foreach (a[x]) a[x] < 3; }
         endclass)",
      R"(class c; rand int x; endclass function automatic int f(c h);
         return h.randomize(x); endfunction)",
      R"(class c; rand int x; endclass function automatic int f(c h);
         return h.randomize() with { x < 3; }; endfunction)",
      R"(class c; rand int x; endclass function automatic int f(c h);
         return h.randomize() with (x) { x < 3; }; endfunction)",
      "typedef struct {int x;} s; s v = '{x: 1}; int w = v.x;",
      "typedef union tagged {int x; int B;} u; u v = tagged x 3;",
  });
}

TEST(PackageExport, NamesTakenFromAPackageDirectlyAreNotHandedOn) {
  ExpectXNotHandedOn({
      "int v = p1::x;",
      "int v = p0::x;",
      "import p0::x; int v = x;",
  });
}

TEST(PackageExport, TypesTakenFromAPackageDirectlyAreNotHandedOn) {
  ExpectNotHandedOn({
      {"xt", "p1::xt v;"},
      {"xt", "typedef p1::xt t;"},
      {"xt", "int v = p1::xt'(3);"},
      {"xn", "nettype real q with p1::xn::f;"},
  });
}

TEST(PackageExport, APatternOfMoreValuesThanMembersIsReported) {
  ElabFixture f;
  EXPECT_FALSE(
      ElabOk(ImportThroughAnExport(
                 "x", "typedef struct {int a; int b;} s; s v = '{1, 2, x};"),
             f));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "positional struct pattern has 3 elements, but struct has 2 members", 3,
      "10.9.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
}

TEST(PackageExport, KeysThatNameAMemberAreNotHandedOn) {
  ExpectXNotHandedOn({
      R"(typedef struct {int x;} n; typedef struct {n a; int b;} s;
         s v = '{a: '{x: 1}, b: 2};)",
      R"(typedef struct {int x;} n; typedef struct {n a; int b;} s;
         s v = '{'{x: 1}, 2};)",
      "typedef struct {int x;} s; s v[2] = '{'{x: 1}, '{x: 2}};",
      "typedef struct {int x;} s; s v[2] = '{2{'{x: 1}}};",
      "typedef struct {int x;} s; class q; s v = '{x: 1}; endclass",
      R"(typedef struct {int x;} s; function automatic int f();
         s v = '{x: 1}; return v.x; endfunction)",
      R"(typedef struct {int x;} s; function automatic int f(int c);
         s v; v = c ? '{x: 1} : '{x: 2}; return v.x; endfunction)",
      R"(typedef struct {int x;} s; function automatic s f();
         return '{x: 1}; endfunction)",
      R"(typedef struct {int x;} s; function automatic int f(s a);
         return a == s'{x: 1}; endfunction)",
      R"(class o; typedef struct {int x;} s; endclass
         function automatic int f(o::s a); return a == o::s'{x: 1};
         endfunction)",
  });
}

TEST(PackageExport, TheCandidateValueOfABinIsNotHandedOn) {
  ElabFixture f;
  EXPECT_FALSE(
      ElabOk("package p1; int item = 3; endpackage\n"
             "package p2; import p1::*; export p1::*;\n"
             "  covergroup g(int a); coverpoint a\n"
             "    { bins b = {[0:9]} with (item > 3); } endgroup\n"
             "endpackage\n"
             "module top;\n"
             "  import p2::item;\n"
             "endmodule\n",
             f));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "explicit import of 'p2::item', which package 'p2' "
                            "neither declares nor exports",
                            7, "26.3"));
}

TEST(PackageExport, AReturnedPatternOutsideASubroutineHasNoTarget) {
  auto r = Parse(
      "package p; import q::*; export q::*;\n"
      "  checker k; initial return '{x: 1}; endchecker\n"
      "endpackage\n");
  ASSERT_NE(r.cu, nullptr);
  RecordPackageReferences(*r.cu);
  EXPECT_TRUE(r.cu->packages[0]->names_referred_to.contains("x"));
}

TEST(PackageExport, AnUnreferencedClassHidesNoOtherPackagesClass) {
  ElabFixture f;
  EXPECT_FALSE(
      ElabOk("package p1; class C; int m; endclass endpackage\n"
             "package p2; import p1::*; export p1::*; endpackage\n"
             "package p0; class C; mailbox m; endclass endpackage\n"
             "module top; import p2::*; import p0::*;\n"
             "  C h;\n"
             "  initial begin\n"
             "    h.m.put();\n"
             "  end\n"
             "endmodule\n",
             f));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "method 'put' of class 'mailbox' takes at least 1 "
                            "argument; 0 given",
                            7, "G.4"));
}

TEST(PackageExport, PatternIdentifiersAreNotHandedOn) {
  constexpr std::string_view kUnion =
      "typedef union tagged {int A; int B;} u; function automatic int f(u v);";
  for (std::string_view body : {
           "case (v) matches tagged A .x: return x; default: return 0;"
           " endcase",
           "case (v) matches tagged A .x &&& x > 1: return 1;"
           " default: return 0; endcase",
           "if (v matches tagged A .x) return x; return 0;",
           "if (v matches tagged A .x &&& x > 1) return 1; return 0;",
           "return v matches tagged A .x ? x : 0;",
       }) {
    const std::string kItems = std::format("{} {} endfunction", kUnion, body);
    ExpectXNotHandedOn({kItems});
  }
}

TEST(PackageExport, FormalsOfAssertionsAndCoverageAreNotHandedOn) {
  ExpectXNotHandedOn({
      "sequence s(x); x ##1 1; endsequence",
      "sequence s; int x; (1, x = 1) ##1 x == 1; endsequence",
      "property s(x); x; endproperty",
      "covergroup g(int x); coverpoint x; endgroup",
      "covergroup g with function sample(int x); coverpoint x; endgroup",
      R"(covergroup g(int a, int b); x: coverpoint a; coverpoint b;
         cross x, b; endgroup)",
      R"(covergroup g(int a, int b); x: coverpoint a; coverpoint b;
         c: cross x, b { bins z = c with (x > 1); } endgroup)",
      "checker k(int x); int y; always_comb y = x; endchecker",
      "checker k; int x; int y; always_comb y = x; endchecker",
  });
}

TEST(PackageExport, FormalsAndValuesOfProductionsAreNotHandedOn) {
  ExpectXNotHandedOn({
      R"(task t; randsequence(m) m: v(1); v(int x): { $display(x); };
         endsequence endtask)",
      R"(task t; randsequence(m) m: x { $display(x); }; int x: { return 1; };
         endsequence endtask)",
  });
}

void ExpectExportRefused(const std::string& src, std::string_view name,
                         std::string_view package, int line) {
  SCOPED_TRACE(src);
  ElabFixture f;
  EXPECT_FALSE(ElabOk(src, f));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      std::format("'{}' is not a candidate for import from package '{}'", name,
                  package),
      line, "26.6"));
}

constexpr std::string_view kWildcardExports[] = {"export *::*;",
                                                 "export p1::*;"};

TEST(PackageExport, AnUnreferencedCandidateIsNoCandidateForANamedExport) {
  for (const std::string_view kExport : kWildcardExports) {
    ExpectExportRefused(std::format("package p1; int x = 1; endpackage\n"
                                    "package p2; import p1::*; {} endpackage\n"
                                    "package p3; import p2::*;\n"
                                    "  export p2::x;\n"
                                    "endpackage\n",
                                    kExport),
                        "x", "p2", 4);
  }
}

TEST(PackageExport, ACandidateHiddenByAFormalIsNoCandidateForANamedExport) {
  for (const std::string_view kExport : kWildcardExports) {
    ExpectExportRefused(
        std::format("package p1; int x = 1; endpackage\n"
                    "package p2; import p1::*; {}\n"
                    "  function automatic int f(int x); return x; endfunction\n"
                    "endpackage\n"
                    "package p3; import p2::*;\n"
                    "  export p2::x;\n"
                    "endpackage\n",
                    kExport),
        "x", "p2", 6);
  }
}

TEST(PackageExport, AnUnreferencedCandidateIsNotHandedOnThroughAChain) {
  for (const std::string_view kExport : kWildcardExports) {
    ExpectExportRefused(
        std::format("package p1; int x = 1; endpackage\n"
                    "package p2; import p1::*; {} endpackage\n"
                    "package p3; import p2::*; export p2::*; endpackage\n"
                    "package p4; import p3::*;\n"
                    "  export p3::x;\n"
                    "endpackage\n",
                    kExport),
        "x", "p3", 5);
  }
}

TEST(PackageExport, AnImportedCandidateIsACandidateForANamedExport) {
  for (const std::string_view kExport : kWildcardExports) {
    for (const std::string_view kImported :
         {"import p1::*; int q = x;", "import p1::x;",
          "import p1::*; export p1::x;",
          "import p1::*; sequence s; x; endsequence"}) {
      SCOPED_TRACE(kImported);
      EXPECT_TRUE(ElabOk(
          std::format("package p1; int x = 1; endpackage\n"
                      "package p2; {} {} endpackage\n"
                      "package p3; import p2::*; int r = x; export p2::*;\n"
                      "endpackage\n"
                      "package p4; import p3::*; import p2::*;\n"
                      "  export p2::x; export p3::x;\n"
                      "endpackage\n"
                      "module top; import p4::x; int a = x; endmodule\n",
                      kImported, kExport)));
    }
  }
}

TEST(PackageExport, StarExportHandsOnTheStdNamesItImports) {
  const std::string kPackages =
      "package p; import std::process; export *::*; endpackage\n"
      "package q; import std::*; export *::*; int v = 1; endpackage\n";
  EXPECT_TRUE(ElabOk(kPackages + "module m; import p::process; import q::*;\n"
                                 "  int y; initial y = v;\n"
                                 "endmodule\n"));
  ElabFixture f;
  ElaborateSrc(kPackages + "module m;\n  import p::mailbox;\nendmodule\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "explicit import of 'p::mailbox', which package "
                            "'p' neither declares nor exports",
                            4, "26.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(PackageExport, StarExportHandsOnANameImportedByNameAndByWildcard) {
  const std::string kPackages =
      "package q; int x = 1; int z = 2; int u = 3; endpackage\n"
      "package p; import q::*; import q::x; export *::*; int w = z;\n"
      "endpackage\n";
  EXPECT_TRUE(ElabOk(kPackages + "module m; import p::*;\n"
                                 "  int y; initial y = x + z + w;\n"
                                 "endmodule\n"));
  ElabFixture f;
  ElaborateSrc(kPackages +
                   "module m; import p::*;\n"
                   "  int y; initial y = u;\n"
                   "endmodule\n",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "reference to unresolved identifier 'u'", 5,
                            "23.9"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
