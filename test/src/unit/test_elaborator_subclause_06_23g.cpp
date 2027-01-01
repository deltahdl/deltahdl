#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "elaborator/referenced_enumerations.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_enum_member.h"
#include "fixture_elaborator.h"
#include "helpers_designs_reported.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr std::string_view kNested =
    "struct { int k; struct { int a; } v; } w;\n";

struct ReferencedAggregate {
  std::string_view ahead;
  std::string_view inside;
  std::string_view reference;
};

constexpr ReferencedAggregate kReferences[] = {
    {"", kNested, "var type(w) r;\n"},
    {"", kNested, "var type(w) r0;\nvar type(r0) r;\n"},
    {"", kNested, "typedef type(w) t;\nt r;\n"},
    {"", "union { int k; struct { int a; } v; } w;\n", "var type(w) r;\n"},
    {"", "struct packed { bit k; struct packed { bit a; } v; } w;\n",
     "var type(w) r;\n"},
    {"package p;\nstruct { int k; struct { int a; } v; } w;\nendpackage\n", "",
     "var type(p::w) r;\n"},
    {"package p;\nstruct { int k; struct { int a; } v; } w;\nendpackage\n",
     "import p::w;\n", "var type(w) r;\n"},
    {"package p;\ntypedef struct { int a; } in_t;\n"
     "struct { int k; in_t v; } w;\nendpackage\n",
     "", "var type(p::w) r;\n"},
    {kNested, "", "var type(w) r;\n"},
};

std::string Selecting(const ReferencedAggregate& from,
                      std::string_view member) {
  return std::string(from.ahead)
      .append("module m;\nint x;\n")
      .append(from.inside)
      .append(from.reference)
      .append("initial x = r.v.")
      .append(member)
      .append(";\nendmodule\n");
}

TEST(AggregateTypeReferenceElaborator, GivesTheObjectTheReferencedMembers) {
  for (const ReferencedAggregate& from : kReferences) {
    const std::string kSource = Selecting(from, "a");
    SCOPED_TRACE(kSource);
    ElabFixture f;
    ElaborateSrc(kSource, f);
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(AggregateTypeReferenceElaborator, GivesTheObjectNoOtherMember) {
  for (const ReferencedAggregate& from : kReferences) {
    const std::string kSource = Selecting(from, "nosuch");
    SCOPED_TRACE(kSource);
    ElabFixture f;
    ElaborateSrc(kSource, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "has no member named 'nosuch'",
                              LineHolding(kSource, "initial x"), "23.7"));
  }
}

constexpr std::string_view kDeclaringEnumerations =
    "package p;\n"
    "struct { int k; enum { PA, PB } e; } pw;\n"
    "endpackage\n"
    "class X #(type T = int);\n  T v;\nendclass\n"
    "module m;\n"
    "struct { int k; enum { A, B } e; } w;\n";

constexpr std::string_view kTakingThem[] = {
    "var type(w) r;\n",
    "var type(w) r [2];\n",
    "typedef type(w) t;\nt r;\n",
    "X #(type(w)) r;\n",
    "localparam type T = type(w);\nT r;\n",
    "X #(.T(type(w))) r;\n",
    "struct { int j; type(w) f; } r;\n",
    "var type(p::pw) r;\n",
};

std::ptrdiff_t TimesDeclared(const RtlirModule& mod, std::string_view name) {
  return std::ranges::count(mod.enum_constants, name, &RtlirEnumMember::name);
}

TEST(AggregateTypeReferenceElaborator,
     DeclaresNoMemberEnumerationsConstantsAgain) {
  for (std::string_view taking : kTakingThem) {
    const std::string kSource = std::string(kDeclaringEnumerations)
                                    .append(taking)
                                    .append("endmodule\n");
    SCOPED_TRACE(kSource);
    ElabFixture f;
    const RtlirDesign* design = ElaborateSrc(kSource, f);
    ASSERT_NE(design, nullptr);
    EXPECT_FALSE(f.has_errors);
    EXPECT_EQ(TimesDeclared(*design->top_modules[0], "A"), 1);
    EXPECT_EQ(TimesDeclared(*design->top_modules[0], "B"), 1);
    EXPECT_EQ(TimesDeclared(*design->top_modules[0], "PA"), 0);
  }
}

constexpr std::string_view kHierarchicalMembers[] = {
    "  struct { type(u.x) f; } s;\n",
    "  struct { struct { type(u.x) f; } v; } s;\n",
    "  initial begin\n    struct { type(u.x) f; } s;\n  end\n",
    "  class C;\n    struct { type(u.x) f; } s;\n  endclass\n",
    "  function void f(input struct { type(u.x) f; } s);\n  endfunction\n",
};

TEST(MemberTypeReferenceElaborator, ReportsAHierarchicalOperand) {
  for (std::string_view declaration : kHierarchicalMembers) {
    const std::string kSource =
        std::string("module sub;\n  int x;\nendmodule\nmodule m;\n  sub u();\n")
            .append(declaration)
            .append("endmodule\n");
    SCOPED_TRACE(kSource);
    ElabFixture f;
    ElaborateSrc(kSource, f);
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "type operator argument uses a hierarchical reference, which the type "
        "operator does not accept",
        LineHolding(kSource, "struct"), "6.23"));
  }
}

TEST(MemberTypeReferenceElaborator, AcceptsANameOfItsOwnScope) {
  for (std::string_view declaration : kHierarchicalMembers) {
    std::string source = std::string("module m;\n  int x;\n")
                             .append(declaration)
                             .append("endmodule\n");
    source.replace(source.find("u.x"), 3, "x");
    SCOPED_TRACE(source);
    ElabFixture f;
    ElaborateSrc(source, f);
    EXPECT_FALSE(f.has_errors);
  }
}

constexpr std::string_view kDeclarationsOfAScope =
    "parameter W = 5;\n"
    "typedef byte k_t;\n"
    "class C; endclass\n"
    "int i;\n"
    "logic [W-1:0] v;\n"
    "logic [1:0][W-1:0] n;\n"
    "struct packed { logic [W-1:0] a;\n"
    "  struct packed { logic [W-1:0] b; } c; } s;\n"
    "enum logic [W-1:0] { A, B } e;\n"
    "enum byte { D, E } d;\n"
    "enum { F, G } [W-1:0] r;\n"
    "parameter logic [W-1:0] P = 1;\n"
    "function automatic logic [W-1:0] f(); return 1; endfunction\n"
    "logic u [W];\n"
    "logic q [W:3][$];\n"
    "int h [k_t];\n"
    "int y [];\n";

struct OperandWidth {
  std::string_view operand;
  uint32_t width;
};

constexpr OperandWidth kOperandsOfAScope[] = {
    {"@i", 32}, {"@v", 5}, {"@n", 10},  {"@s", 10}, {"@s.a", 5}, {"@e", 5},
    {"@A", 5},  {"@d", 8}, {"@r", 160}, {"@P", 5},  {"@f()", 5},
};

struct ScopeReader {
  std::string_view ahead;
  std::string_view after;
  std::string_view import;
  std::string_view prefix;
};

constexpr ScopeReader kReadersOfAScope[] = {
    {"package p;\n", "endpackage\n", "", "p::"},
    {"package p;\n", "endpackage\n", "  import p::*;\n", ""},
    {"", "", "", "$unit::"},
    {"", "", "", ""},
};

std::string ReadFromAModule(const ScopeReader& reader,
                            std::string_view operand) {
  std::string named(operand);
  if (named.starts_with('@')) named.replace(0, 1, reader.prefix);
  return std::format(
      "{}{}{}module m;\n  parameter W = 9;\n  typedef shortint k_t;\n{}"
      "  var type({}) x;\nendmodule\n",
      reader.ahead, kDeclarationsOfAScope, reader.after, reader.import, named);
}

const RtlirVariable* ReferencingVariable(const std::string& source,
                                         ElabFixture& f) {
  const RtlirDesign* design = ElaborateSrc(source, f, "m");
  EXPECT_FALSE(f.has_errors);
  if (design == nullptr) return nullptr;
  const auto& variables = design->top_modules[0]->variables;
  auto found = std::ranges::find(variables, "x", &RtlirVariable::name);
  return found == variables.end() ? nullptr : &*found;
}

TEST(ScopeTypeReferenceElaborator, BoundsReadTheConstantsOfTheOperandsScope) {
  for (const ScopeReader& reader : kReadersOfAScope) {
    for (const OperandWidth& row : kOperandsOfAScope) {
      const std::string kSource = ReadFromAModule(reader, row.operand);
      SCOPED_TRACE(kSource);
      ElabFixture f;
      const RtlirVariable* x = ReferencingVariable(kSource, f);
      ASSERT_NE(x, nullptr);
      EXPECT_EQ(x->width, row.width);
    }
  }
}

TEST(ScopeTypeReferenceElaborator,
     UnpackedDimensionsReadTheNamesOfTheOperandsScope) {
  for (const ScopeReader& reader : kReadersOfAScope) {
    const auto kReference = [&](std::string_view operand, ElabFixture& f) {
      return ReferencingVariable(ReadFromAModule(reader, operand), f);
    };
    SCOPED_TRACE(ReadFromAModule(reader, "@u"));
    ElabFixture fixed;
    const RtlirVariable* u = kReference("@u", fixed);
    ASSERT_NE(u, nullptr);
    EXPECT_EQ(u->unpacked_size, 5U);
    ElabFixture queued;
    const RtlirVariable* q = kReference("@q", queued);
    ASSERT_NE(q, nullptr);
    EXPECT_EQ(q->unpacked_size, 3U);
    ElabFixture indexed;
    const RtlirVariable* h = kReference("@h", indexed);
    ASSERT_NE(h, nullptr);
    EXPECT_TRUE(h->is_assoc);
    EXPECT_EQ(h->assoc_index_width, 8U);
    ElabFixture sized;
    const RtlirVariable* y = kReference("@y", sized);
    ASSERT_NE(y, nullptr);
    EXPECT_TRUE(y->is_dynamic);
  }
}

constexpr std::string_view kImportsOfTypes[] = {
    "import q::*;",
    "import q::t, q::k_t;",
    "import r::*; import q::t, q::k_t;",
    "import q::t, q::k_t; import r::*;",
};

TEST(ScopeTypeReferenceElaborator, TypeNamesFollowThePackagesImports) {
  for (std::string_view imports : kImportsOfTypes) {
    const std::string kPackages = std::format(
        "package q; typedef logic [4:0] t; typedef byte k_t; endpackage\n"
        "package r; typedef logic [2:0] t; typedef int k_t; endpackage\n"
        "package p;\n  {}\n  t v;\n  struct packed {{ t a; }} s;\n"
        "  int h [k_t];\nendpackage\n"
        "module m;\n  typedef logic [8:0] t;\n  typedef shortint k_t;\n",
        imports);
    SCOPED_TRACE(kPackages);
    ElabFixture f;
    const RtlirVariable* v =
        ReferencingVariable(kPackages + "  var type(p::v) x;\nendmodule\n", f);
    ASSERT_NE(v, nullptr);
    EXPECT_EQ(v->width, 5U);
    ElabFixture g;
    const RtlirVariable* s =
        ReferencingVariable(kPackages + "  var type(p::s) x;\nendmodule\n", g);
    ASSERT_NE(s, nullptr);
    EXPECT_EQ(s->width, 5U);
    ElabFixture i;
    const RtlirVariable* h =
        ReferencingVariable(kPackages + "  var type(p::h) x;\nendmodule\n", i);
    ASSERT_NE(h, nullptr);
    EXPECT_EQ(h->assoc_index_width, 8U);
  }
}

TEST(ScopeTypeReferenceElaborator, AnImportedMemberConstantIsOfItsEnumeration) {
  ElabFixture f;
  const RtlirVariable* x = ReferencingVariable(
      "package p;\n"
      "  typedef struct packed {\n"
      "    enum logic [2:0] { SA, SB } m;\n"
      "    logic [4:0] n;\n"
      "  } st;\n"
      "endpackage\n"
      "module m;\n"
      "  import p::SA;\n"
      "  var type(SA) x;\n"
      "endmodule\n",
      f);
  ASSERT_NE(x, nullptr);
  EXPECT_EQ(x->width, 3U);
}

struct ReferencedEnumeration {
  std::string_view ahead;
  std::string_view inside;
  std::ptrdiff_t declared;
};

constexpr std::string_view kUnitEnumeration = "enum { A, B } e;\n";
constexpr std::string_view kPackageEnumeration =
    "package p;\nenum { A, B } e;\nendpackage\n";
constexpr std::string_view kPackageEnumerationType =
    "package p;\ntypedef enum { A, B } t;\nendpackage\n";
constexpr std::string_view kClassEnumeration =
    "class C;\ntypedef enum { A, B } t;\nendclass\n";

constexpr ReferencedEnumeration kEnumerationReferences[] = {
    {"", "enum { A, B } e;\nvar type(e) x;\n", 1},
    {"", "enum { A, B } e;\nvar type(A) x;\n", 1},
    {"", "enum { A, B } e;\ntypedef type(e) t;\nt x;\n", 1},
    {"", "enum { A, B } e;\ntypedef type(A) t;\nt x;\n", 1},
    {"", "enum { A, B } e;\nlocalparam type T = type(e);\nT x;\n", 1},
    {"", "struct { int k; enum { A, B } m; } s;\nvar type(s.m) x;\n", 1},
    {"", "enum { A, B } a [2];\nvar type(a[0]) x;\n", 1},
    {kUnitEnumeration, "var type($unit::e) x;\n", 0},
    {kUnitEnumeration, "var type($unit::A) x;\n", 0},
    {kUnitEnumeration, "var type(e) x;\n", 0},
    {kUnitEnumeration, "typedef type($unit::e) t;\nt x;\n", 0},
    {kUnitEnumeration, "localparam type T = type($unit::e);\nT x;\n", 0},
    {kUnitEnumeration, "localparam type T = type($unit::A);\nT x;\n", 0},
    {"", "enum { A, B } e;\nparameter type T = type(e);\nT x;\n", 1},
    {"", "localparam type T = type(enum { A, B });\nT x;\n", 1},
    {kPackageEnumeration, "var type(p::e) x;\n", 0},
    {kPackageEnumeration, "typedef type(p::A) t;\nt x;\n", 0},
    {kPackageEnumeration, "import p::*;\nvar type(e) x;\n", 0},
    {kPackageEnumeration, "import p::e;\nvar type(e) x;\n", 0},
    {kPackageEnumerationType, "import p::t;\nimport p::A;\nvar type(A) x;\n",
     0},
    {"class C;\nstatic enum { A, B } sp;\nendclass\n", "var type(C::sp) x;\n",
     0},
    {"class C;\nenum { A, B } p;\nendclass\n", "var type(C::A) x;\n", 0},
    {kClassEnumeration, "var type(C::A) x;\n", 0},
    {kClassEnumeration, "typedef type(C::A) t;\nt x;\n", 0},
    {kClassEnumeration, "localparam type T = type(C::A);\nT x;\n", 0},
    {"class K;\nenum { A, B } p;\nendclass\nclass C extends K;\nendclass\n",
     "var type(C::A) x;\n", 0},
    {"class K;\nstatic byte A;\nendclass\n"
     "class C extends K;\ntypedef enum { A, B } t;\nendclass\n",
     "var type(C::A) x;\n", 0},
    {"package p;\nclass C;\ntypedef enum { A, B } t;\nendclass\nendpackage\n",
     "var type(p::C::A) x;\n", 0},
    {"", "class C;\ntypedef enum { A, B } t;\nendclass\nvar type(C::A) x;\n",
     0},
};

std::string ConstantsOfX(const RtlirModule& mod) {
  auto x = std::ranges::find(mod.variables, "x", &RtlirVariable::name);
  if (x == mod.variables.end()) return "no x";
  const auto* members = EnumerationNamed(mod, x->enum_type_name);
  if (members == nullptr) return "no enumeration";
  std::string names;
  for (const RtlirEnumMember& member : *members)
    names.append(member.name).append(";");
  return names;
}

void ExpectReferenceOnly(const RtlirModule& mod,
                         const ReferencedEnumeration& from) {
  EXPECT_EQ(TimesDeclared(mod, "A"), from.declared);
  EXPECT_EQ(TimesDeclared(mod, "B"), from.declared);
  EXPECT_EQ(ConstantsOfX(mod), "A;B;");
}

TEST(EnumerationTypeReferenceElaborator, StandsForTheEnumerationItRefersTo) {
  for (const ReferencedEnumeration& from : kEnumerationReferences) {
    const std::string kSource =
        std::format("{}module m;\n{}endmodule\n", from.ahead, from.inside);
    SCOPED_TRACE(kSource);
    ElabFixture f;
    const RtlirDesign* design = ElaborateSrc(kSource, f, "m");
    ASSERT_NE(design, nullptr);
    EXPECT_FALSE(f.has_errors);
    ExpectReferenceOnly(*design->top_modules[0], from);
  }
}

TEST(EnumerationTypeReferenceElaborator, StandsForItInEveryInstance) {
  for (const ReferencedEnumeration& from : kEnumerationReferences) {
    const std::string kSource = std::format(
        "{}module sub;\n{}endmodule\nmodule m;\nsub u1();\nsub u2();\n"
        "endmodule\n",
        from.ahead, from.inside);
    SCOPED_TRACE(kSource);
    ElabFixture f;
    const RtlirDesign* design = ElaborateSrc(kSource, f, "m");
    ASSERT_NE(design, nullptr);
    EXPECT_FALSE(f.has_errors);
    const auto& instances = design->top_modules[0]->children;
    ASSERT_EQ(instances.size(), 2U);
    ExpectReferenceOnly(*instances[0].resolved, from);
    ExpectReferenceOnly(*instances[1].resolved, from);
  }
}

struct HeaderReference {
  std::string_view ahead;
  std::string_view type;
  std::ptrdiff_t declared;
};

constexpr HeaderReference kHeaderReferences[] = {
    {kUnitEnumeration, "type($unit::e)", 0},
    {kUnitEnumeration, "type($unit::A)", 0},
    {kUnitEnumeration, "type(e)", 0},
    {kPackageEnumeration, "type(p::e)", 0},
    {kClassEnumeration, "type(C::A)", 0},
    {"", "type(enum { A, B })", 1},
};

constexpr std::string_view kHeaders[] = {
    "module sub #(type T = {}) ();\nT x;\nendmodule\n",
    "module sub #(localparam type T = {}) ();\nT x;\nendmodule\n",
    "interface sub #(type T = {}) ();\nT x;\nendinterface\n",
    "program sub #(type T = {}) ();\nT x;\nendprogram\n",
};

TEST(EnumerationTypeReferenceElaborator, StandsForItAsAHeadersDefault) {
  for (const HeaderReference& from : kHeaderReferences) {
    for (std::string_view header : kHeaders) {
      const std::string kSource =
          std::string(from.ahead)
              .append(std::vformat(header, std::make_format_args(from.type)))
              .append("module m;\nsub u1();\nsub u2();\nendmodule\n");
      SCOPED_TRACE(kSource);
      ElabFixture f;
      const RtlirDesign* design = ElaborateSrc(kSource, f, "m");
      ASSERT_NE(design, nullptr);
      EXPECT_FALSE(f.has_errors);
      const auto& instances = design->top_modules[0]->children;
      ASSERT_EQ(instances.size(), 2U);
      for (const auto& instance : instances) {
        EXPECT_EQ(TimesDeclared(*instance.resolved, "A"), from.declared);
        EXPECT_EQ(TimesDeclared(*instance.resolved, "B"), from.declared);
        EXPECT_EQ(ConstantsOfX(*instance.resolved), "A;B;");
      }
    }
  }
}

TEST(EnumerationTypeReferenceElaborator,
     ASpecializationsConstantKeepsItsValue) {
  for (const auto& [kClass, kValues] :
       {std::pair{"C#(5)", std::vector<int64_t>{5, 6}},
        std::pair{"C#()", std::vector<int64_t>{3, 4}}}) {
    const std::string kSource = std::format(
        "class C #(int N = 3);\ntypedef enum {{ A = N, B }} t;\n"
        "endclass\nmodule m;\nvar type({}::A) x;\nendmodule\n",
        kClass);
    SCOPED_TRACE(kSource);
    ElabFixture f;
    const RtlirDesign* design = ElaborateSrc(kSource, f, "m");
    ASSERT_NE(design, nullptr);
    EXPECT_FALSE(f.has_errors);
    const RtlirModule& mod = *design->top_modules[0];
    ASSERT_EQ(ConstantsOfX(mod), "A;B;");
    std::vector<int64_t> values;
    for (const RtlirEnumMember& member :
         *EnumerationNamed(mod, mod.variables.front().enum_type_name))
      values.push_back(member.value);
    EXPECT_EQ(values, kValues);
  }
}

TEST(EnumerationTypeReferenceElaborator, AClassConstantsTypeIsItsEnumeration) {
  const std::string kClasses =
      "class C;\ntypedef enum { A, B } t;\nendclass\n"
      "class S #(int N = 3);\ntypedef enum { A = N, B } t;\nendclass\n"
      "package p;\n"
      "class C;\ntypedef enum { A, B } t;\nendclass\nendpackage\n";
  for (const auto& [kCompared, kHolds] :
       {std::pair{"type(C::A) == type(C::t)", 1},
        std::pair{"type(p::C::A) == type(p::C::t)", 1},
        std::pair{"type(S#(5)::A) == type(S#(5)::t)", 1},
        std::pair{"type(C::A) == type(p::C::A)", 0},
        std::pair{"type(p::C::A) == type(int)", 0},
        std::pair{"type(S#(5)::A) == type(int)", 0}}) {
    SCOPED_TRACE(kCompared);
    ElabFixture f;
    const RtlirDesign* design =
        ElaborateSrc(kClasses + "module m;\nlocalparam int P = " + kCompared +
                         ";\nendmodule\n",
                     f, "m");
    ASSERT_NE(design, nullptr);
    EXPECT_FALSE(f.has_errors);
    EXPECT_EQ(design->top_modules[0]->params.front().resolved_value, kHolds);
  }
}

constexpr std::string_view kUnitReferences[] = {
    "var type($unit::e) x;\n",
    "var type($unit::A) x;\n",
    "typedef type($unit::e) t;\nt x;\n",
    "localparam type T = type($unit::e);\nT x;\n",
};

constexpr std::string_view kOwnEnumerations[] = {
    "enum { C, A } own;\n",
    "enum { C, A } e;\n",
    "typedef enum { C, A } own;\n",
};

TEST(EnumerationTypeReferenceElaborator, LeavesItsNamesToTheModule) {
  for (std::string_view reference : kUnitReferences) {
    for (std::string_view own : kOwnEnumerations) {
      for (const std::string& inside : {std::format("{}{}", reference, own),
                                        std::format("{}{}", own, reference)}) {
        SCOPED_TRACE(inside);
        ElabFixture f;
        const RtlirDesign* design = ElaborateSrc(
            std::format("{}module m;\n{}endmodule\n", kUnitEnumeration, inside),
            f, "m");
        ASSERT_NE(design, nullptr);
        EXPECT_FALSE(f.has_errors);
        EXPECT_EQ(TimesDeclared(*design->top_modules[0], "A"), 1);
        EXPECT_EQ(TimesDeclared(*design->top_modules[0], "C"), 1);
        EXPECT_EQ(ConstantsOfX(*design->top_modules[0]), "A;B;");
      }
    }
  }
}

constexpr std::string_view kBlocksReferring[] = {
    "var type($unit::e) x;\nenum { C, A } y;\ny = A;\n",
    "enum { C, A } y;\nvar type($unit::e) x;\ny = A;\n",
    "var type($unit::e) x;\nbegin\nenum { C, A } y;\ny = A;\nend\n",
    "int A;\nvar type($unit::e) x;\nA = 3;\n",
    "int A;\nbegin\nvar type($unit::e) x;\nA = 3;\nend\n",
    "typedef type($unit::e) t;\nt x;\nint A;\nA = 3;\n",
};

TEST(EnumerationTypeReferenceElaborator, LeavesItsNamesToTheBlock) {
  for (std::string_view block : kBlocksReferring) {
    const std::string kSource =
        std::format("{}module m;\ninitial begin\n{}end\nendmodule\n",
                    kUnitEnumeration, block);
    SCOPED_TRACE(kSource);
    ElabFixture f;
    ElaborateSrc(kSource, f, "m");
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(EnumerationTypeReferenceElaborator, KeepsTheEnumerationsNamesTaken) {
  const std::string kSource =
      "module m;\n"
      "enum { A, B } e;\n"
      "var type(e) x;\n"
      "enum { C, A } own;\n"
      "endmodule\n";
  ElabFixture f;
  ElaborateSrc(kSource, f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "enum member name 'A' is already declared in this scope",
                    LineHolding(kSource, "own"), "6.19"));
}

std::string AssigningTo(std::string_view declaration) {
  return std::format(
      "module m;\n"
      "enum {{ A, B }} e;\n"
      "typedef type(e) t1;\n"
      "typedef type(A) t2;\n"
      "typedef enum {{ C, D }} other;\n"
      "t1 x;\n"
      "{} y;\n"
      "initial x = y;\n"
      "endmodule\n",
      declaration);
}

TEST(EnumerationTypeReferenceElaborator, TwoNamesOfOneEnumerationMatch) {
  ElabFixture f;
  ElaborateSrc(AssigningTo("t2"), f);
  EXPECT_FALSE(f.has_errors);
}

TEST(EnumerationTypeReferenceElaborator, AnotherEnumerationNeedsACast) {
  const std::string kSource = AssigningTo("other");
  ElabFixture f;
  ElaborateSrc(kSource, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "value of enum type 'other' assigned to enum "
                            "variable of type 't1' without cast",
                            LineHolding(kSource, "initial"), "6.19.3"));
}

TEST(TypeOfAPortsOutsideName, IsOfNoSignal) {
  ExpectEachReported("23.9", {
                                 {R"(module mid(.w(x));
  input [7:0] x;
  var type(w) y;
endmodule
)",
                                  "reference to unresolved identifier 'w'", 3},
                             });
}

}  // namespace
