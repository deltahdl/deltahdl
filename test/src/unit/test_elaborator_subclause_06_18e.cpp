#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr std::string_view kTop = "module top;\nendmodule\n";

struct CircularTypedef {
  std::string_view form;
  std::string_view source;
  std::string_view message;
  std::string_view at;
};

constexpr std::string_view kTBeforeItsDeclaration =
    "declaration of type 't' does not precede this reference to it";

constexpr std::string_view kTWithoutADataType =
    "typedef 't' does not resolve to a data type";

constexpr CircularTypedef kThroughTheirOwnClass[] = {
    {"its class",
     "class C;\n"
     "  typedef C::t t;\n"
     "endclass\n",
     kTBeforeItsDeclaration, "typedef C::t t;"},
    {"its class, from another typedef of the class",
     "class C;\n"
     "  typedef C::u t;\n"
     "  typedef t u;\n"
     "endclass\n",
     "declaration of type 'u' does not precede this reference to it",
     "typedef C::u t;"},
    {"its class in a package",
     "package p;\n"
     "  class C;\n"
     "    typedef p::C::t t;\n"
     "  endclass\n"
     "endpackage\n",
     kTBeforeItsDeclaration, "typedef p::C::t t;"},
    {"its class nested in another",
     "class O;\n"
     "  class C;\n"
     "    typedef O::C::t t;\n"
     "  endclass\n"
     "endclass\n",
     kTBeforeItsDeclaration, "typedef O::C::t t;"},
    {"a specialization of its class",
     "class C #(type T = int);\n"
     "  typedef C#(T)::t t;\n"
     "endclass\n",
     kTBeforeItsDeclaration, "typedef C#(T)::t t;"},
    {"a specialization given one more argument each time",
     "class C #(type T = int);\n"
     "  typedef C#(C#(T))::t t;\n"
     "endclass\n",
     kTBeforeItsDeclaration, "typedef C#(C#(T))::t t;"},
    {"a class nested in a specialization",
     "class O #(type T = int);\n"
     "  class N;\n"
     "    typedef T t;\n"
     "  endclass\n"
     "endclass\n"
     "class D;\n"
     "  typedef O#(D::t)::N::t t;\n"
     "endclass\n",
     kTBeforeItsDeclaration, "typedef O#(D::t)::N::t t;"},
    {"a type operator",
     "class C;\n"
     "  typedef type(C::t) t;\n"
     "endclass\n",
     kTBeforeItsDeclaration, "typedef type(C::t) t;"},
    {"its package in a type operator",
     "package p;\n"
     "  typedef type(p::t) t;\n"
     "endpackage\n",
     kTBeforeItsDeclaration, "typedef type(p::t) t;"},
    {"a local type parameter",
     "class C;\n"
     "  localparam type t = C::t;\n"
     "endclass\n",
     kTBeforeItsDeclaration, "localparam type t = C::t;"},
    {"a type operator in a type argument",
     "class G #(type T = int);\n"
     "  typedef T t;\n"
     "endclass\n"
     "class D;\n"
     "  typedef G#(type(D::t))::t t;\n"
     "endclass\n",
     kTBeforeItsDeclaration, "typedef G#(type(D::t))::t t;"},
    {"a type argument that names it",
     "class G #(type T = int);\n"
     "  typedef T t;\n"
     "endclass\n"
     "class D;\n"
     "  typedef G#(D::t)::t t;\n"
     "endclass\n",
     kTBeforeItsDeclaration, "typedef G#(D::t)::t t;"},
};

constexpr CircularTypedef kThroughAForwardTypedef[] = {
    {"a typedef of a second class declared forward without a keyword",
     "typedef D;\n"
     "class C;\n"
     "  typedef D::t t;\n"
     "endclass\n"
     "class D;\n"
     "  typedef C::t t;\n"
     "endclass\n",
     kTWithoutADataType, "typedef C::t t;"},
    {"typedefs declared forward again after they are defined",
     "typedef class D;\n"
     "class C;\n"
     "  typedef D::t t;\n"
     "endclass\n"
     "class D;\n"
     "  typedef C::t t;\n"
     "  typedef t;\n"
     "endclass\n",
     kTWithoutADataType, "typedef C::t t;"},
    {"the base type of an enumeration",
     "typedef t;\n"
     "typedef enum t {A, B} u;\n"
     "typedef u t;\n",
     kTWithoutADataType, "typedef u t;"},
    {"the compilation unit",
     "typedef t;\n"
     "typedef $unit::t t;\n",
     kTWithoutADataType, "typedef $unit::t t;"},
    {"a type of its own scope",
     "typedef t;\n"
     "typedef t::x t;\n",
     kTWithoutADataType, "typedef t::x t;"},
    {"a typedef of a second class",
     "typedef class D;\n"
     "class C;\n"
     "  typedef D::t t;\n"
     "endclass\n"
     "class D;\n"
     "  typedef C::t t;\n"
     "endclass\n",
     kTWithoutADataType, "typedef C::t t;"},
    {"typedefs of three classes",
     "typedef class D;\n"
     "typedef class E;\n"
     "class C;\n"
     "  typedef D::t t;\n"
     "endclass\n"
     "class D;\n"
     "  typedef E::t t;\n"
     "endclass\n"
     "class E;\n"
     "  typedef C::t t;\n"
     "endclass\n",
     kTWithoutADataType, "typedef C::t t;"},
    {"a class derived from its own",
     "typedef class D;\n"
     "class B;\n"
     "  typedef D::t t;\n"
     "endclass\n"
     "class D extends B;\n"
     "endclass\n",
     kTWithoutADataType, "typedef D::t t;"},
    {"a typedef outside its class",
     "typedef class C;\n"
     "typedef C::t u;\n"
     "class C;\n"
     "  typedef u t;\n"
     "endclass\n",
     kTWithoutADataType, "typedef u t;"},
    {"a typedef of its class",
     "typedef class C;\n"
     "typedef C D;\n"
     "class C;\n"
     "  typedef D::t t;\n"
     "endclass\n",
     kTWithoutADataType, "typedef D::t t;"},
};

void ExpectReportedOnce(const CircularTypedef& circular) {
  SCOPED_TRACE(circular.form);
  const std::string kSource = std::string(circular.source) + std::string(kTop);
  ElabFixture f;
  ElaborateSrc(kSource, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), circular.message,
                            LineHolding(kSource, circular.at), "6.18"))
      << kSource;
  EXPECT_EQ(f.diag.ErrorCount(), 1u) << kSource;
}

TEST(CircularClassTypedef, OneThatNamesItselfThroughItsClassIsReportedOnce) {
  for (const CircularTypedef& circular : kThroughTheirOwnClass)
    ExpectReportedOnce(circular);
}

TEST(CircularClassTypedef, OneThatAForwardTypedefClosesIsReportedOnce) {
  for (const CircularTypedef& circular : kThroughAForwardTypedef)
    ExpectReportedOnce(circular);
}

constexpr std::string_view kPlacesOfAClass[] = {
    "module top;\n"
    "  class C;\n"
    "    typedef C::t t;\n"
    "  endclass\n"
    "endmodule\n",
    "module top;\n"
    "  if (1) begin : g\n"
    "    class C;\n"
    "      typedef C::t t;\n"
    "    endclass\n"
    "  end\n"
    "endmodule\n",
    "module top;\n"
    "  module inner;\n"
    "    class C;\n"
    "      typedef C::t t;\n"
    "    endclass\n"
    "  endmodule\n"
    "endmodule\n",
    "interface top;\n"
    "  class C;\n"
    "    typedef C::t t;\n"
    "  endclass\n"
    "endinterface\n",
    "program top;\n"
    "  class C;\n"
    "    typedef C::t t;\n"
    "  endclass\n"
    "endprogram\n",
};

TEST(CircularClassTypedef, OneIsReportedOnceWhereverItsClassIsDeclared) {
  for (std::string_view place : kPlacesOfAClass) {
    const std::string kSource(place);
    ElabFixture f;
    ElaborateSrc(kSource, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kTBeforeItsDeclaration,
                              LineHolding(kSource, "typedef C::t t;"), "6.18"))
        << kSource;
    EXPECT_EQ(f.diag.ErrorCount(), 1u) << kSource;
  }
}

constexpr std::string_view kOfTwoPackages[] = {
    "package p;\n"
    "  typedef q::t t;\n"
    "endpackage\n"
    "package q;\n"
    "  typedef p::t t;\n"
    "endpackage\n",
    "package p;\n"
    "  class C;\n"
    "    typedef q::C::t t;\n"
    "  endclass\n"
    "endpackage\n"
    "package q;\n"
    "  class C;\n"
    "    typedef p::C::t t;\n"
    "  endclass\n"
    "endpackage\n",
};

TEST(CircularClassTypedef, OneOfTwoPackagesIsReportedBesideTheirOrder) {
  for (std::string_view packages : kOfTwoPackages) {
    const std::string kSource = std::string(packages) + std::string(kTop);
    const uint32_t kLine = LineHolding(kSource, "typedef q::");
    ElabFixture f;
    ElaborateSrc(kSource, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kTBeforeItsDeclaration,
                              kLine, "6.18"))
        << kSource;
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "reference to package 'q', which is declared after the reference",
        kLine, "3.12"))
        << kSource;
    EXPECT_EQ(f.diag.ErrorCount(), 2u) << kSource;
  }
}

constexpr std::string_view kUsesOfTheType[] = {
    "module top;\n  C c = new;\nendmodule\n",
    "module top;\n  C::t v;\nendmodule\n",
    ("module top;\n"
     "  function automatic C::t f();\n"
     "    return 1;\n"
     "  endfunction\n"
     "endmodule\n"),
    ("module top;\n"
     "  function automatic void f(C::t v);\n"
     "  endfunction\n"
     "endmodule\n"),
    ("module top;\n"
     "  initial begin\n"
     "    automatic C::t v;\n"
     "  end\n"
     "endmodule\n"),
};

TEST(CircularClassTypedef, OneIsReportedOnceWhereverItsNameIsUsed) {
  for (std::string_view use : kUsesOfTheType) {
    const std::string kSource =
        "class C;\n  typedef C::t t;\nendclass\n" + std::string(use);
    ElabFixture f;
    ElaborateSrc(kSource, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kTBeforeItsDeclaration,
                              LineHolding(kSource, "typedef C::t t;"), "6.18"))
        << kSource;
    EXPECT_EQ(f.diag.ErrorCount(), 1u) << kSource;
  }
}

constexpr std::string_view kMembersOfTheType[] = {
    "  t v;\n",
    "  static t s;\n",
    "  function void f(t v);\n  endfunction\n",
    "  function t f();\n    return 1;\n  endfunction\n",
    "  static function void f();\n    C::t l;\n  endfunction\n",
};

TEST(CircularClassTypedef, OneIsReportedOnceWhereAMemberHasTheType) {
  for (std::string_view member : kMembersOfTheType) {
    const std::string kSource = "class C;\n  typedef C::t t;\n" +
                                std::string(member) +
                                "endclass\n"
                                "module top;\n  C c = new;\nendmodule\n";
    ElabFixture f;
    ElaborateSrc(kSource, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kTBeforeItsDeclaration,
                              LineHolding(kSource, "typedef C::t t;"), "6.18"))
        << kSource;
    EXPECT_EQ(f.diag.ErrorCount(), 1u) << kSource;
  }
}

struct ResolvedTypedef {
  std::string_view form;
  std::string_view declarations;
  std::string_view type;
};

constexpr ResolvedTypedef kResolved[] = {
    {"another class's typedef of the same name",
     "class D;\n"
     "  typedef logic [4:0] t;\n"
     "endclass\n"
     "class C;\n"
     "  typedef D::t t;\n"
     "endclass\n",
     "C::t"},
    {"the base class's typedef of the same name",
     "class B;\n"
     "  typedef logic [4:0] t;\n"
     "endclass\n"
     "class C extends B;\n"
     "  typedef B::t t;\n"
     "endclass\n",
     "C::t"},
    {"a typedef of a class declared later",
     "typedef class D;\n"
     "class C;\n"
     "  typedef D::u t;\n"
     "endclass\n"
     "class D;\n"
     "  typedef logic [4:0] u;\n"
     "  typedef C::t v;\n"
     "endclass\n",
     "D::v"},
};

uint32_t WidthOfV(const RtlirDesign* design) {
  if (design == nullptr || design->top_modules.empty()) return 0;
  for (const auto& v : design->top_modules[0]->variables) {
    if (v.name == "v") return v.width;
  }
  return 0;
}

TEST(CircularClassTypedef, OneThatEndsInADataTypeResolvesToIt) {
  for (const ResolvedTypedef& resolved : kResolved) {
    SCOPED_TRACE(resolved.form);
    const std::string kSource = std::string(resolved.declarations) +
                                "module top;\n"
                                "  typedef " +
                                std::string(resolved.type) +
                                " w;\n"
                                "  w v;\n"
                                "endmodule\n";
    ElabFixture f;
    const RtlirDesign* design = ElaborateSrc(kSource, f);
    EXPECT_FALSE(f.has_errors) << kSource;
    EXPECT_EQ(WidthOfV(design), 5u) << kSource;
  }
}

constexpr std::string_view kNotCircular[] = {
    ("typedef logic [4:0] t;\n"
     "class C;\n"
     "  typedef t t;\n"
     "  typedef t;\n"
     "endclass\n"),
    ("class G #(type T = int);\n"
     "  typedef T t;\n"
     "endclass\n"
     "class C;\n"
     "  typedef G#(.T())::t t;\n"
     "endclass\n"),
    ("class O #(type T = int);\n"
     "  class N;\n"
     "    typedef T t;\n"
     "  endclass\n"
     "endclass\n"
     "class C;\n"
     "  typedef O#(O#(int)::N::t)::N::t t;\n"
     "endclass\n"),
    ("typedef logic [4:0] t;\n"
     "class C;\n"
     "  typedef t t;\n"
     "endclass\n"),
    ("class G #(type T = int);\n"
     "  typedef T t;\n"
     "endclass\n"
     "class C;\n"
     "  typedef G#(G#(logic [4:0])::t)::t t;\n"
     "endclass\n"),
    ("class G #(type T = int);\n"
     "  typedef T t;\n"
     "endclass\n"
     "class C extends G#(G#(int)::t);\n"
     "  typedef G#(t)::t u;\n"
     "endclass\n"),
};

TEST(CircularClassTypedef, OneThatMeetsItsNameInAnotherScopeIsNotReported) {
  for (std::string_view declarations : kNotCircular) {
    const std::string kSource = std::string(declarations) + std::string(kTop);
    ElabFixture f;
    ElaborateSrc(kSource, f);
    EXPECT_FALSE(f.has_errors) << kSource;
  }
}

}  // namespace
