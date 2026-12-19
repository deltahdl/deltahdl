#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <string>
#include <string_view>

#include "elaborator/rtlir.h"
#include "elaborator/rtlir_enum_member.h"
#include "fixture_elaborator.h"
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
    "var type(w) r;\n",           "var type(w) r [2];\n",
    "typedef type(w) t;\nt r;\n", "X #(type(w)) r;\n",
    "X #(.T(type(w))) r;\n",      "struct { int j; type(w) f; } r;\n",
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

}  // namespace
