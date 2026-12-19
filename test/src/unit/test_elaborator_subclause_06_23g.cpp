#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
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

}  // namespace
