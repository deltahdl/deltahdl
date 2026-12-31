#include <gtest/gtest.h>

#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "fixture_library_binding_vpi_run.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class MembersOfATypeParametersType : public LibraryBindingVpiRun {
 protected:
  static int KindOf(vpiHandle obj) {
    return obj == nullptr ? 0 : vpi_get(vpiType, obj);
  }

  static std::string NameOf(vpiHandle obj) {
    const char* name = obj == nullptr ? nullptr : vpi_get_str(vpiName, obj);
    return name == nullptr ? "" : name;
  }

  static vpiHandle TypeOf(const std::string& scope, std::string_view member) {
    vpiHandle structure = Named(vpiTypedef, By(scope), "s_t");
    vpiHandle found = structure == nullptr
                          ? nullptr
                          : Named(vpiTypespecMember, structure, member);
    return found == nullptr ? nullptr : vpi_handle(vpiTypespec, found);
  }

  static void ExpectStructure(vpiHandle typespec, const std::string& name,
                              const std::vector<std::string>& members) {
    EXPECT_EQ(KindOf(typespec), vpiStructTypespec);
    EXPECT_EQ(NameOf(typespec), name);
    ASSERT_NE(typespec, nullptr);
    EXPECT_EQ(NamesOf(vpiTypespecMember, typespec), members);
  }
};

constexpr const char* kInstances =
    "typedef struct { int u; } unit_t;\n"
    "module ports #(parameter type T = unit_t);\n"
    "  typedef struct { logic own; } in_t;\n"
    "  typedef struct { T m; } s_t;\n"
    "endmodule\n"
    "module items;\n"
    "  typedef struct { logic own; } in_t;\n"
    "  parameter type T = in_t;\n"
    "  typedef struct { T m; } s_t;\n"
    "endmodule\n"
    "module top;\n"
    "  typedef struct { logic f, g; } in_t;\n"
    "  typedef struct { logic hiding; } unit_t;\n"
    "  typedef enum {X, Y} e_t;\n"
    "  class C; endclass\n"
    "  ports p_default(); items i_default();\n"
    "  ports #(in_t) p_struct(); items #(in_t) i_struct();\n"
    "  ports #(e_t) p_enum(); items #(e_t) i_enum();\n"
    "  ports #(logic [3:0]) p_vector(); items #(logic [3:0]) i_vector();\n"
    "  ports #(C) p_class(); items #(C) i_class();\n"
    "endmodule\n";

TEST_F(MembersOfATypeParametersType, ADefaultStructureIsTheMembersTypespec) {
  Run(kInstances);
  ExpectStructure(TypeOf("top.p_default", "m"), "unit_t", {"u"});
  ExpectStructure(TypeOf("top.i_default", "m"), "in_t", {"own"});
}

TEST_F(MembersOfATypeParametersType,
       AnOverridingStructureIsTheInstantiatingModules) {
  Run(kInstances);
  ExpectStructure(TypeOf("top.p_struct", "m"), "in_t", {"f", "g"});
  ExpectStructure(TypeOf("top.i_struct", "m"), "in_t", {"f", "g"});
}

TEST_F(MembersOfATypeParametersType, AnOverridingEnumerationIsReached) {
  Run(kInstances);
  for (const char* scope : {"top.p_enum", "top.i_enum"}) {
    SCOPED_TRACE(scope);
    vpiHandle typespec = TypeOf(scope, "m");
    EXPECT_EQ(KindOf(typespec), vpiEnumTypespec);
    EXPECT_EQ(NameOf(typespec), "e_t");
  }
}

TEST_F(MembersOfATypeParametersType, AnOverridingKeywordTypeIsReached) {
  Run(kInstances);
  for (const char* scope : {"top.p_vector", "top.i_vector"}) {
    SCOPED_TRACE(scope);
    vpiHandle typespec = TypeOf(scope, "m");
    EXPECT_EQ(KindOf(typespec), vpiLogicTypespec);
    ASSERT_NE(typespec, nullptr);
    EXPECT_EQ(BoundsOf(typespec), (std::vector<int>{3, 0}));
  }
}

TEST_F(MembersOfATypeParametersType, AnOverridingClassIsReached) {
  Run(kInstances);
  for (const char* scope : {"top.p_class", "top.i_class"}) {
    SCOPED_TRACE(scope);
    vpiHandle typespec = TypeOf(scope, "m");
    EXPECT_EQ(KindOf(typespec), vpiClassTypespec);
    ASSERT_NE(typespec, nullptr);
    EXPECT_EQ(NameOf(vpi_handle(vpiClassDefn, typespec)), "C");
  }
}

constexpr const char* kPlaces =
    "package pk;\n"
    "  localparam type T = shortint;\n"
    "  typedef struct { T m; } s_t;\n"
    "endpackage\n"
    "module leaf #(parameter type T = byte);\n"
    "  typedef struct { T m; } s_t;\n"
    "endmodule\n"
    "interface ifc #(parameter type T = byte);\n"
    "  typedef struct { T m; } s_t;\n"
    "endinterface\n"
    "module mid #(parameter type T = byte);\n"
    "  typedef struct { logic own; } in_t;\n"
    "  leaf #(T) handed_on();\n"
    "  if (1) begin : g\n"
    "    typedef struct { logic block; } in_t;\n"
    "    leaf #(in_t) in_block();\n"
    "  end\n"
    "endmodule\n"
    "module top;\n"
    "  typedef struct { logic f; } in_t;\n"
    "  mid #(in_t) u();\n"
    "  leaf #(in_t) many [2]();\n"
    "  ifc #(in_t) i();\n"
    "endmodule\n";

TEST_F(MembersOfATypeParametersType, ATypeHandedOnByAnInstanceIsReached) {
  Run(kPlaces);
  ExpectStructure(TypeOf("top.u.handed_on", "m"), "in_t", {"f"});
}

TEST_F(MembersOfATypeParametersType, ATypeOfTheInstancesBlockIsReached) {
  Run(kPlaces);
  ExpectStructure(TypeOf("top.u.g.in_block", "m"), "in_t", {"block"});
}

TEST_F(MembersOfATypeParametersType, ATypeGivenToEachOfManyIsReached) {
  Run(kPlaces);
  ExpectStructure(TypeOf("top.many[0]", "m"), "in_t", {"f"});
  ExpectStructure(TypeOf("top.many[1]", "m"), "in_t", {"f"});
}

TEST_F(MembersOfATypeParametersType, ATypeGivenToAnInterfaceIsReached) {
  Run(kPlaces);
  ExpectStructure(TypeOf("top.i", "m"), "in_t", {"f"});
}

TEST_F(MembersOfATypeParametersType, APackagesParameterIsReached) {
  Run(kPlaces);
  EXPECT_EQ(KindOf(TypeOf("pk", "m")), vpiShortIntTypespec);
}

TEST_F(MembersOfATypeParametersType, ATypeAConfigurationSetsIsReached) {
  RunUnderConfig(
      "typedef struct { logic f; } unit_t;\n"
      "module top #(parameter type T = byte);\n"
      "  typedef struct { T m; } s_t;\n"
      "endmodule\n"
      "config cfg;\n"
      "  design top;\n"
      "  instance top use #(.T(unit_t));\n"
      "endconfig\n");
  ExpectStructure(TypeOf("top", "m"), "unit_t", {"f"});
}

TEST_F(MembersOfATypeParametersType, ATypeGivenToASecondTopIsReached) {
  RunUnderConfig(
      "typedef struct { logic f; } unit_t;\n"
      "module first #(parameter type T = byte);\n"
      "  typedef struct { T m; } s_t;\n"
      "endmodule\n"
      "module second #(parameter type T = byte);\n"
      "  typedef struct { T m; } s_t;\n"
      "endmodule\n"
      "config cfg;\n"
      "  design first second;\n"
      "  instance second use #(.T(unit_t));\n"
      "endconfig\n");
  EXPECT_EQ(KindOf(TypeOf("first", "m")), vpiByteTypespec);
  ExpectStructure(TypeOf("second", "m"), "unit_t", {"f"});
}

TEST_F(MembersOfATypeParametersType, ABlocksLikeNamedParameterIsNotTaken) {
  Run("module top;\n"
      "  if (1) begin : g\n"
      "    localparam type L = longint;\n"
      "  end\n"
      "  localparam type L = shortint;\n"
      "  typedef struct { L m; } s_t;\n"
      "endmodule\n");
  EXPECT_EQ(KindOf(TypeOf("top", "m")), vpiShortIntTypespec);
}

TEST_F(MembersOfATypeParametersType, AClassNamedWithoutAParameterIsReached) {
  Run("package pk;\n"
      "  class K; endclass\n"
      "  typedef struct { K m; } s_t;\n"
      "endpackage\n"
      "module top #(parameter type T = byte);\n"
      "  class C; endclass\n"
      "  typedef struct { C m; } s_t;\n"
      "  if (1) begin : g\n"
      "    typedef struct { C m; } s_t;\n"
      "  end\n"
      "endmodule\n");
  for (const auto& [kScope, kClass] :
       {std::pair{"pk", "K"}, std::pair{"top", "C"}, std::pair{"top.g", "C"}}) {
    SCOPED_TRACE(kScope);
    vpiHandle typespec = TypeOf(kScope, "m");
    EXPECT_EQ(KindOf(typespec), vpiClassTypespec);
    ASSERT_NE(typespec, nullptr);
    EXPECT_EQ(NameOf(vpi_handle(vpiClassDefn, typespec)), kClass);
  }
}

TEST_F(MembersOfATypeParametersType, ATypeWithNoTypespecLeavesTheOthers) {
  Run("module leaf #(parameter type T = byte);\n"
      "  typedef struct { shortint m; } s_t;\n"
      "endmodule\n"
      "module top;\n"
      "  covergroup cg; endgroup\n"
      "  typedef cg alias_t;\n"
      "  localparam type L = cg;\n"
      "  typedef struct { int m; } s_t;\n"
      "  leaf #(cg) u();\n"
      "endmodule\n");
  EXPECT_EQ(KindOf(TypeOf("top", "m")), vpiIntTypespec);
  EXPECT_EQ(KindOf(TypeOf("top.u", "m")), vpiShortIntTypespec);
}

constexpr const char* kOtherUses =
    "package pk; localparam type S = shortint; endpackage\n"
    "module leaf #(parameter type T = byte);\n"
    "  T v;\n"
    "  typedef T alias_t;\n"
    "  typedef pk::S scoped_t;\n"
    "  class B #(type U = int); endclass\n"
    "  class D extends B #(T); endclass\n"
    "endmodule\n"
    "module top;\n"
    "  typedef struct { logic f, g; } in_t;\n"
    "  class P #(int W = 1); int x; endclass\n"
    "  leaf #(in_t) u();\n"
    "  typedef P #(3) p3_t;\n"
    "  leaf #(p3_t) c();\n"
    "endmodule\n";

TEST_F(MembersOfATypeParametersType, AVariableAndATypedefReachTheTypeToo) {
  Run(kOtherUses);
  ExpectStructure(vpi_handle(vpiTypespec, By("top.u.v")), "in_t", {"f", "g"});
  vpiHandle alias = Named(vpiTypedef, By("top.u"), "alias_t");
  ExpectStructure(alias, "alias_t", {"f", "g"});
  ExpectStructure(vpi_handle(vpiTypedefAlias, alias), "in_t", {"f", "g"});
}

TEST_F(MembersOfATypeParametersType, ATypedefOfAPackagesParameterReachesIt) {
  Run(kOtherUses);
  vpiHandle scoped = Named(vpiTypedef, By("top.u"), "scoped_t");
  EXPECT_EQ(KindOf(scoped), vpiShortIntTypespec);
  EXPECT_EQ(NameOf(scoped), "scoped_t");
}

TEST_F(MembersOfATypeParametersType, AnExtendsClauseIsAssignedTheTypeToo) {
  Run(kOtherUses);
  vpiHandle derived = Named(vpiClassDefn, By("top.u"), "D");
  ASSERT_NE(derived, nullptr);
  const std::vector<vpiHandle> kAssigns =
      ObjectsOf(vpiParamAssign,
                vpi_handle(vpiClassTypespec, vpi_handle(vpiExtends, derived)));
  ASSERT_EQ(kAssigns.size(), 1U);
  ExpectStructure(vpi_handle(vpiRhs, kAssigns[0]), "in_t", {"f", "g"});
}

TEST_F(MembersOfATypeParametersType, AClassVariableStaysOfItsSpecialization) {
  Run(kOtherUses);
  vpiHandle typespec = vpi_handle(vpiClassTypespec, By("top.c.v"));
  EXPECT_EQ(KindOf(typespec), vpiClassTypespec);
  ASSERT_NE(typespec, nullptr);
  EXPECT_EQ(NamesOf(vpiVariables, typespec), (std::vector<std::string>{"x"}));
  EXPECT_EQ(IntsOf(vpiParameter, typespec), (std::vector<int>{3}));
}

constexpr const char* kDefaults =
    "class unit_c; endclass\n"
    "typedef enum {U, V} unit_e;\n"
    "module top #(parameter type PE = unit_e, parameter type PC = unit_c,\n"
    "             parameter type PK = bit [6:1]);\n"
    "  typedef enum {X, Y} e_t;\n"
    "  class C; endclass\n"
    "  parameter type BE = e_t;\n"
    "  parameter type BC = C;\n"
    "  parameter type BK = shortint;\n"
    "  typedef struct { PE pe; PC pc; PK pk; BE be; BC bc; BK bk; } s_t;\n"
    "endmodule\n";

TEST_F(MembersOfATypeParametersType, ADefaultEnumerationIsReached) {
  Run(kDefaults);
  EXPECT_EQ(KindOf(TypeOf("top", "pe")), vpiEnumTypespec);
  EXPECT_EQ(NameOf(TypeOf("top", "pe")), "unit_e");
  EXPECT_EQ(KindOf(TypeOf("top", "be")), vpiEnumTypespec);
  EXPECT_EQ(NameOf(TypeOf("top", "be")), "e_t");
}

TEST_F(MembersOfATypeParametersType, ADefaultClassIsReached) {
  Run(kDefaults);
  for (const auto& [kMember, kClass] :
       {std::pair{"pc", "unit_c"}, std::pair{"bc", "C"}}) {
    SCOPED_TRACE(kMember);
    vpiHandle typespec = TypeOf("top", kMember);
    EXPECT_EQ(KindOf(typespec), vpiClassTypespec);
    ASSERT_NE(typespec, nullptr);
    EXPECT_EQ(NameOf(vpi_handle(vpiClassDefn, typespec)), kClass);
  }
}

TEST_F(MembersOfATypeParametersType, ADefaultKeywordTypeIsReached) {
  Run(kDefaults);
  vpiHandle vector = TypeOf("top", "pk");
  EXPECT_EQ(KindOf(vector), vpiBitTypespec);
  ASSERT_NE(vector, nullptr);
  EXPECT_EQ(BoundsOf(vector), (std::vector<int>{6, 1}));
  EXPECT_EQ(KindOf(TypeOf("top", "bk")), vpiShortIntTypespec);
}

}  // namespace
}  // namespace delta
