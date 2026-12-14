#include <gtest/gtest.h>

#include <vector>

#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_model_helpers2.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

TEST(VariableModel, BackwardCompatibilityKindEquivalences) {
  EXPECT_EQ(vpiVarBit, vpiRegBit);
  EXPECT_TRUE(VpiIsLogicVarType(vpiLogicVar));
  EXPECT_TRUE(VpiIsLogicVarType(vpiReg));
  EXPECT_TRUE(VpiIsArrayVarType(vpiArrayVar));
  EXPECT_TRUE(VpiIsArrayVarType(vpiRegArray));
  EXPECT_FALSE(VpiIsLogicVarType(vpiBitVar));
  EXPECT_FALSE(VpiIsArrayVarType(vpiStructVar));
}

TEST(VariableModel, ArrayMemberReadsArrayVarParent) {
  VpiObject array_var;
  array_var.type = vpiArrayVar;
  VpiObject element;
  element.type = vpiLogicVar;
  element.parent = &array_var;
  EXPECT_TRUE(VpiVariableIsArrayMember(&element));

  VpiObject reg_array;
  reg_array.type = vpiRegArray;
  element.parent = &reg_array;
  EXPECT_TRUE(VpiVariableIsArrayMember(&element));

  VpiObject struct_var;
  struct_var.type = vpiStructVar;
  element.parent = &struct_var;
  EXPECT_FALSE(VpiVariableIsArrayMember(&element));

  element.parent = nullptr;
  EXPECT_FALSE(VpiVariableIsArrayMember(&element));
  EXPECT_FALSE(VpiVariableIsArrayMember(nullptr));
}

TEST(VariableModel, StructUnionMemberReadsStructOrUnionParent) {
  VpiObject struct_var;
  struct_var.type = vpiStructVar;
  VpiObject member;
  member.type = vpiIntVar;
  member.parent = &struct_var;
  EXPECT_TRUE(VpiVariableIsStructUnionMember(&member));

  VpiObject union_var;
  union_var.type = vpiUnionVar;
  member.parent = &union_var;
  EXPECT_TRUE(VpiVariableIsStructUnionMember(&member));

  VpiObject array_var;
  array_var.type = vpiArrayVar;
  member.parent = &array_var;
  EXPECT_FALSE(VpiVariableIsStructUnionMember(&member));
  EXPECT_FALSE(VpiVariableIsStructUnionMember(nullptr));
}

TEST(VariableModel, InitializationExpressionReachedThroughExpr) {
  VpiObject init;
  VpiObject var;
  var.decl_facts.init_expr = &init;
  EXPECT_EQ(VpiVariableInitExpr(&var), &init);

  VpiObject typespec;
  VpiObject uninitialized;
  uninitialized.children.push_back(&typespec);
  EXPECT_EQ(VpiVariableInitExpr(&uninitialized), nullptr);
  EXPECT_EQ(VpiVariableInitExpr(nullptr), nullptr);
}

TEST(VariableModel, ValuePropertyAvailability) {
  EXPECT_FALSE(VpiVariableHasValueProperty(vpiArrayVar, false));
  EXPECT_FALSE(VpiVariableHasValueProperty(vpiClassVar, false));
  EXPECT_FALSE(VpiVariableHasValueProperty(vpiVirtualInterfaceVar, false));
  EXPECT_FALSE(VpiVariableHasValueProperty(vpiStructVar, false));
  EXPECT_TRUE(VpiVariableHasValueProperty(vpiStructVar, true));
  EXPECT_FALSE(VpiVariableHasValueProperty(vpiUnionVar, false));
  EXPECT_TRUE(VpiVariableHasValueProperty(vpiUnionVar, true));
  EXPECT_TRUE(VpiVariableHasValueProperty(vpiLogicVar, false));
  EXPECT_TRUE(VpiVariableHasValueProperty(vpiIntVar, false));
}

TEST(VariableModel, IsRandomizedReflectsActiveness) {
  EXPECT_TRUE(VpiIsRandomized(true));
  EXPECT_FALSE(VpiIsRandomized(false));
}

TEST(VariableModel, ScalarVectorForBitAndLogicVar) {
  VpiScalarVectorQuery q;
  q.var_type = vpiLogicVar;
  q.has_packed_dimension = false;
  EXPECT_TRUE(VpiVariableScalar(q));
  EXPECT_FALSE(VpiVariableVector(q));

  q.has_packed_dimension = true;
  EXPECT_FALSE(VpiVariableScalar(q));
  EXPECT_TRUE(VpiVariableVector(q));

  q.var_type = vpiBitVar;
  q.has_packed_dimension = false;
  EXPECT_TRUE(VpiVariableScalar(q));
  EXPECT_FALSE(VpiVariableVector(q));
}

TEST(VariableModel, ScalarVectorForOtherKinds) {
  VpiScalarVectorQuery q;

  q = {};
  q.var_type = vpiVarBit;
  EXPECT_TRUE(VpiVariableScalar(q));
  EXPECT_FALSE(VpiVariableVector(q));

  q = {};
  q.var_type = vpiPackedArrayVar;
  EXPECT_FALSE(VpiVariableScalar(q));
  EXPECT_TRUE(VpiVariableVector(q));

  q = {};
  q.var_type = vpiStructVar;
  q.packed = true;
  EXPECT_TRUE(VpiVariableVector(q));
  q.packed = false;
  EXPECT_FALSE(VpiVariableVector(q));
  EXPECT_FALSE(VpiVariableScalar(q));

  q = {};
  q.var_type = vpiUnionVar;
  q.packed = true;
  EXPECT_TRUE(VpiVariableVector(q));
  q.packed = false;
  EXPECT_FALSE(VpiVariableVector(q));
  EXPECT_FALSE(VpiVariableScalar(q));

  q = {};
  q.var_type = vpiStringVar;
  EXPECT_FALSE(VpiVariableScalar(q));
  EXPECT_FALSE(VpiVariableVector(q));
}

TEST(VariableModel, VectorForAllIntegerTypedKinds) {
  for (int kind : {vpiIntegerVar, vpiTimeVar, vpiShortIntVar, vpiIntVar,
                   vpiLongIntVar, vpiByteVar}) {
    VpiScalarVectorQuery q;
    q.var_type = kind;
    EXPECT_TRUE(VpiVariableVector(q)) << "kind=" << kind;
    EXPECT_FALSE(VpiVariableScalar(q)) << "kind=" << kind;
  }
}

TEST(VariableModel, ScalarVectorDeferForEnumAndArray) {
  VpiScalarVectorQuery enum_q;
  enum_q.var_type = vpiEnumVar;
  enum_q.base_is_scalar = true;
  enum_q.base_is_vector = false;
  EXPECT_TRUE(VpiVariableScalar(enum_q));
  EXPECT_FALSE(VpiVariableVector(enum_q));

  VpiScalarVectorQuery array_q;
  array_q.var_type = vpiArrayVar;
  array_q.element_is_scalar = false;
  array_q.element_is_vector = true;
  EXPECT_FALSE(VpiVariableScalar(array_q));
  EXPECT_TRUE(VpiVariableVector(array_q));
}

TEST(VariableModel, VisibilityRules) {
  EXPECT_EQ(VpiVariableVisibility(false, vpiLocalVis), vpiPublicVis);
  EXPECT_EQ(VpiVariableVisibility(true, vpiPublicVis), vpiPublicVis);
  EXPECT_EQ(VpiVariableVisibility(true, vpiLocalVis), vpiLocalVis);
  EXPECT_EQ(VpiVariableVisibility(true, vpiProtectedVis), vpiProtectedVis);
}

TEST(VariableModel, ClassMemberFullName) {
  EXPECT_EQ(VpiClassMemberFullName(false, "top", "Packet", "Id"), "");
  EXPECT_EQ(VpiClassMemberFullName(true, "top", "Packet", "Id"),
            "top.Packet::Id");
  EXPECT_EQ(VpiClassMemberFullName(true, "", "Packet", "Id"), "Packet::Id");
}

TEST(VariableModel, ConstantSelectRules) {
  VpiConstantSelectQuery q;

  q = {};
  q.has_static_lifetime = true;
  q.has_parent = false;
  EXPECT_TRUE(VpiConstantSelect(q));

  q = {};
  q.has_static_lifetime = true;
  q.has_parent = true;
  q.all_indices_constant = true;
  q.all_elements_static_members = true;
  EXPECT_TRUE(VpiConstantSelect(q));

  q.all_indices_constant = false;
  EXPECT_FALSE(VpiConstantSelect(q));

  q.all_indices_constant = true;
  q.all_elements_static_members = false;
  EXPECT_FALSE(VpiConstantSelect(q));
}

TEST(VariableModel, ADecompiledMemberNameCarriesEveryPrefix) {
  VpiVariableNameParts parts;
  parts.member_prefixes = {"str1", "inner1"};
  parts.member = "j1";
  EXPECT_EQ(VpiVariableDecompile(parts), "str1.inner1.j1");
}

TEST(VariableModel, ADecompiledNameCarriesItsOwnIndexSuffix) {
  VpiVariableNameParts arr;
  arr.member = "arr1";
  arr.index_suffix = "[1][9]";
  EXPECT_EQ(VpiVariableDecompile(arr), "arr1[1][9]");

  VpiVariableNameParts vec;
  vec.member_prefixes = {"str1"};
  vec.member = "vec";
  vec.index_suffix = "[5]";
  EXPECT_EQ(VpiVariableDecompile(vec), "str1.vec[5]");
}

TEST(VariableModel, ScalarAndVectorOfABitAVariableAndAnotherKind) {
  VpiContext ctx;
  const VpiContextInstallation kInstalled(ctx);
  VpiObject bit;
  bit.type = vpiRegBit;
  EXPECT_EQ(vpi_get(vpiScalar, VpiHandleOf(&bit)), 1);
  EXPECT_EQ(vpi_get(vpiVector, VpiHandleOf(&bit)), 0);
  VpiObject var;
  var.type = vpiIntVar;
  EXPECT_EQ(vpi_get(vpiScalar, VpiHandleOf(&var)), 0);
  VpiObject scope;
  scope.type = vpiModule;
  EXPECT_EQ(vpi_get(vpiVector, VpiHandleOf(&scope)), 0);
}

TEST(VariableModel, AStringVarWithNoStorageHasNoCharacters) {
  VpiContext ctx;
  const VpiContextInstallation kInstalled(ctx);
  VpiObject str;
  str.type = vpiStringVar;
  EXPECT_EQ(vpi_get(vpiSize, VpiHandleOf(&str)), 0);
}

TEST(VariableModel, EveryDrawnKindIsAVariable) {
  for (int type : {vpiShortRealVar, vpiRealVar, vpiShortIntVar, vpiLongIntVar,
                   vpiPackedArrayVar, vpiUnionVar, vpiEnumVar, vpiChandleVar}) {
    EXPECT_TRUE(VpiIsVariablesType(type)) << type;
  }
}

TEST(VariableModel, BitAndIndexedPartSelectsAreVariableSelects) {
  EXPECT_TRUE(VpiIsVariableSelectType(vpiBitSelect));
  EXPECT_TRUE(VpiIsVariableSelectType(vpiIndexedPartSelect));
}

TEST(VariableModel, VisibilityOutsideAClassAndOfOtherKinds) {
  VpiObject loose;
  loose.type = vpiIntVar;
  EXPECT_EQ(VpiObjectVisibility(&loose), vpiPublicVis);
  VpiObject module;
  module.type = vpiModule;
  VpiObject member;
  member.type = vpiIntVar;
  member.parent = &module;
  EXPECT_EQ(VpiObjectVisibility(&member), vpiPublicVis);
  EXPECT_EQ(VpiObjectVisibility(&module), vpiUndefined);
}

TEST(VariableModel, AnAutomaticConstantSelectRestsOnItsIndices) {
  VpiConstantSelectQuery query;
  query.all_indices_constant = true;
  query.all_elements_static_members = true;
  EXPECT_TRUE(VpiConstantSelect(query));
}

}  // namespace
}  // namespace delta
