#include <gtest/gtest.h>

#include <deque>
#include <memory>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/source_mgr.h"
#include "common/types.h"
#include "fixture_diagnosed.h"
#include "fixture_vpi_run.h"
#include "parser/ast_class.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/scheduler.h"
#include "simulator/sim_context.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/variable.h"
#include "simulator/vpi_class_objects.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_design_attach_build.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_pool_keeper.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

TEST(ClassTypespec, SpecializationTypespecCarriesItsResolvedParameterValues) {
  Arena arena;
  ClassDecl decl;
  decl.name = "vector";
  decl.params = {{"size", nullptr}, {"depth", nullptr}};
  decl.localparam_port_names.insert("depth");
  ClassTypeInfo spec;
  spec.name = "vector#(4,8)";
  spec.decl = &decl;
  spec.static_properties["size"] = MakeLogic4VecVal(arena, 32, 4);
  spec.static_properties["depth"] = MakeLogic4VecVal(arena, 32, 8);

  ClassTypespecInfo ts = VpiClassTypespecOf(&spec);

  EXPECT_EQ(ts.kind, ClassTypespecKind::kSpecialization);
  EXPECT_EQ(ts.name, "vector#(4,8)");
  EXPECT_EQ(ts.class_defn, &spec);
  ASSERT_EQ(ts.params.size(), 2u);
  EXPECT_EQ(ts.params[0].name, "size");
  EXPECT_FALSE(ts.params[0].is_local_param);
  EXPECT_EQ(ts.params[1].name, "depth");
  EXPECT_TRUE(ts.params[1].is_local_param);
  ASSERT_EQ(ts.param_assigns.size(), 2u);
  EXPECT_EQ(ts.param_assigns[0].name, "size");
  EXPECT_TRUE(ts.param_assigns[0].has_bound_value);
  EXPECT_EQ(ts.param_assigns[0].bound_value.ToUint64(), 4u);
  EXPECT_EQ(ts.param_assigns[1].name, "depth");
  EXPECT_TRUE(ts.param_assigns[1].has_bound_value);
  EXPECT_EQ(ts.param_assigns[1].bound_value.ToUint64(), 8u);
}

class ClassTypespecsOfARun : public VpiDesignRun {
 protected:
  static int IntValueOf(vpiHandle obj) {
    s_vpi_value value = {};
    value.format = vpiIntVal;
    value.value.integer = -1;
    if (obj != nullptr) vpi_get_value(obj, &value);
    return value.value.integer;
  }

  static vpiHandle SpecializationWith(vpiHandle defn, std::string_view name,
                                      int value) {
    for (vpiHandle typespec : ObjectsOf(vpiClassTypespec, defn)) {
      if (IntValueOf(Named(vpiParameter, typespec, name)) == value) {
        return typespec;
      }
    }
    return nullptr;
  }

  static std::vector<std::pair<std::string, int>> AssignedValues(
      vpiHandle typespec) {
    std::vector<std::pair<std::string, int>> assigned;
    for (vpiHandle assign : ObjectsOf(vpiParamAssign, typespec)) {
      vpiHandle lhs = vpi_handle(vpiLhs, assign);
      assigned.emplace_back(lhs == nullptr ? "" : vpi_get_str(vpiName, lhs),
                            IntValueOf(vpi_handle(vpiRhs, assign)));
    }
    return assigned;
  }

  static vpiHandle ExtendsRhs(const char* scope, const char* derived,
                              std::string_view param) {
    vpiHandle typespec = vpi_handle(
        vpiClassTypespec,
        vpi_handle(vpiExtends, Named(vpiClassDefn, By(scope), derived)));
    for (vpiHandle assign : ObjectsOf(vpiParamAssign, typespec)) {
      vpiHandle lhs = vpi_handle(vpiLhs, assign);
      if (lhs != nullptr && vpi_get_str(vpiName, lhs) == param) {
        return vpi_handle(vpiRhs, assign);
      }
    }
    return nullptr;
  }
};

constexpr const char* kSpecializations =
    "module top;\n"
    "  class B #(int W = 4, int V = 2);\n"
    "    rand int x;\n"
    "    event e;\n"
    "    constraint c { x > 0; }\n"
    "    task t; endtask\n"
    "  endclass\n"
    "  class D extends B #(8); endclass\n"
    "  class E extends B #(.V(5)); endclass\n"
    "  D d = new;\n"
    "  E en = new;\n"
    "  B #(3) b3 = new;\n"
    "  mailbox m = new;\n"
    "  semaphore s = new;\n"
    "endmodule\n";

TEST_F(ClassTypespecsOfARun, ADefnReachesItsSpecializations) {
  Run(kSpecializations);
  vpiHandle b = Named(vpiClassDefn, By("top"), "B");
  ASSERT_NE(b, nullptr);
  vpiHandle three = SpecializationWith(b, "W", 3);
  vpiHandle eight = SpecializationWith(b, "W", 8);
  ASSERT_NE(three, nullptr);
  ASSERT_NE(eight, nullptr);
  EXPECT_NE(three, eight);
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiClassDefn, three)), VpiObjectOf(b));
  EXPECT_EQ(vpi_get(vpiClassType, three), vpiUserDefinedClass);
  EXPECT_NE(vpi_get_str(vpiName, three), nullptr);
}

TEST_F(ClassTypespecsOfARun, ASpecializationReachesItsMembers) {
  Run(kSpecializations);
  vpiHandle three =
      SpecializationWith(Named(vpiClassDefn, By("top"), "B"), "W", 3);
  ASSERT_NE(three, nullptr);
  EXPECT_EQ(NamesOf(vpiVariables, three), (std::vector<std::string>{"x"}));
  EXPECT_EQ(NamesOf(vpiMethods, three), (std::vector<std::string>{"t"}));
  EXPECT_EQ(NamesOf(vpiConstraint, three), (std::vector<std::string>{"c"}));
  EXPECT_EQ(NamesOf(vpiNamedEvent, three), (std::vector<std::string>{"e"}));
  EXPECT_EQ(NamesOf(vpiInternalScope, three), (std::vector<std::string>{"t"}));
  EXPECT_EQ(IntValueOf(Named(vpiParameter, three, "V")), 2);
  EXPECT_EQ(AssignedValues(three),
            (std::vector<std::pair<std::string, int>>{{"W", 3}, {"V", 2}}));
}

TEST_F(ClassTypespecsOfARun, AClassObjsTypespecExtendsItsBasesSpecialization) {
  Run(kSpecializations);
  vpiHandle obj = vpi_handle(vpiClassObj, By("top.d"));
  ASSERT_NE(obj, nullptr);
  vpiHandle typespec = vpi_handle(vpiClassTypespec, obj);
  ASSERT_NE(typespec, nullptr);
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiClassDefn, typespec)),
            VpiObjectOf(Named(vpiClassDefn, By("top"), "D")));
  vpiHandle base = vpi_handle(vpiExtends, typespec);
  ASSERT_NE(base, nullptr);
  EXPECT_EQ(IntValueOf(Named(vpiParameter, base, "W")), 8);
  EXPECT_EQ(vpi_handle(vpiExtends, base), nullptr);
  vpiHandle lexical =
      vpi_handle(vpiClassTypespec,
                 vpi_handle(vpiExtends, Named(vpiClassDefn, By("top"), "D")));
  ASSERT_NE(lexical, nullptr);
  EXPECT_TRUE(NamesOf(vpiVariables, lexical).empty());
}

TEST_F(ClassTypespecsOfARun, AnExtendsClausesTypespecAssignsWhatItWrites) {
  Run(kSpecializations);
  const auto kWritten = [](const char* derived) {
    return AssignedValues(vpi_handle(
        vpiClassTypespec,
        vpi_handle(vpiExtends, Named(vpiClassDefn, By("top"), derived))));
  };
  EXPECT_EQ(kWritten("D"),
            (std::vector<std::pair<std::string, int>>{{"W", 8}, {"V", 2}}));
  EXPECT_EQ(kWritten("E"),
            (std::vector<std::pair<std::string, int>>{{"W", 4}, {"V", 5}}));
}

TEST_F(ClassTypespecsOfARun, AModulesClassVarIsOfItsSpecialization) {
  Run(kSpecializations);
  vpiHandle typespec = vpi_handle(vpiClassTypespec, By("top.b3"));
  ASSERT_NE(typespec, nullptr);
  EXPECT_EQ(IntValueOf(Named(vpiParameter, typespec, "W")), 3);
  EXPECT_EQ(NamesOf(vpiVariables, typespec), (std::vector<std::string>{"x"}));
}

TEST_F(ClassTypespecsOfARun, AnExtendsClausesTypeIsAssignedItsTypespec) {
  Run("module top;\n"
      "  class B2 #(type T = int, int N = 1); endclass\n"
      "  class F extends B2 #(byte); endclass\n"
      "  class G extends B2; endclass\n"
      "endmodule\n");
  const auto kAssigned = [](const char* derived) {
    std::vector<int> kinds;
    vpiHandle typespec = vpi_handle(
        vpiClassTypespec,
        vpi_handle(vpiExtends, Named(vpiClassDefn, By("top"), derived)));
    for (vpiHandle assign : ObjectsOf(vpiParamAssign, typespec)) {
      vpiHandle rhs = vpi_handle(vpiRhs, assign);
      kinds.push_back(rhs == nullptr ? 0 : vpi_get(vpiType, rhs));
    }
    return kinds;
  };
  EXPECT_EQ(kAssigned("F"), (std::vector<int>{vpiByteTypespec, vpiConstant}));
  EXPECT_EQ(kAssigned("G"), (std::vector<int>{vpiIntTypespec, vpiConstant}));
}

TEST_F(ClassTypespecsOfARun, AParameterNamedLikeATypeOfTheUnitKeepsItsName) {
  Run("typedef byte T;\n"
      "module top;\n"
      "  class B #(type T = int, int N = 1);\n"
      "    T v;\n"
      "    function int f(int a); f = T'(a); endfunction\n"
      "  endclass\n"
      "  class D extends B #(.T(T)); endclass\n"
      "  B #(T) b = new;\n"
      "endmodule\n");
  const std::vector<std::string> kDeclared{"N", "T"};
  vpiHandle defn = Named(vpiClassDefn, By("top"), "B");
  EXPECT_EQ(NamesOf(vpiParameter, defn), kDeclared);
  vpiHandle type = Named(vpiParameter, defn, "T");
  ASSERT_NE(type, nullptr);
  EXPECT_STREQ(vpi_get_str(vpiFullName, type), "top.B::T");
  EXPECT_EQ(
      VpiObjectOf(vpi_handle(vpiTypespec, Named(vpiVariables, defn, "v"))),
      VpiObjectOf(type));
  vpiHandle b = By("top.b");
  EXPECT_EQ(NamesOf(vpiParameter, vpi_handle(vpiClassTypespec, b)), kDeclared);
  EXPECT_EQ(NamesOf(vpiParameter, vpi_handle(vpiClassObj, b)), kDeclared);
  vpiHandle given = ExtendsRhs("top", "D", "T");
  ASSERT_NE(given, nullptr);
  EXPECT_EQ(vpi_get(vpiType, given), vpiByteTypespec);
  vpiHandle cast =
      vpi_handle(vpiRhs, vpi_handle(vpiStmt, Named(vpiMethods, defn, "f")));
  ASSERT_NE(cast, nullptr);
  EXPECT_STREQ(vpi_get_str(vpiDecompile, cast), "T'(a)");
}

TEST_F(ClassTypespecsOfARun, AnExtendsClausesNamedTypeIsAssignedItsTypespec) {
  Run("module top;\n"
      "  typedef bit [3:0] nib_t;\n"
      "  class C; endclass\n"
      "  class B3 #(type T = nib_t, type U = int); endclass\n"
      "  class H extends B3 #(.U(C)); endclass\n"
      "  class J extends B3 #(nib_t, nib_t); endclass\n"
      "endmodule\n");
  vpiHandle nib = Named(vpiTypedef, By("top"), "nib_t");
  ASSERT_NE(nib, nullptr);
  EXPECT_EQ(VpiObjectOf(ExtendsRhs("top", "H", "T")), VpiObjectOf(nib));
  EXPECT_EQ(VpiObjectOf(ExtendsRhs("top", "J", "T")), VpiObjectOf(nib));
  EXPECT_EQ(VpiObjectOf(ExtendsRhs("top", "J", "U")), VpiObjectOf(nib));
  vpiHandle c = ExtendsRhs("top", "H", "U");
  ASSERT_NE(c, nullptr);
  EXPECT_EQ(vpi_get(vpiType, c), vpiClassTypespec);
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiClassDefn, c)),
            VpiObjectOf(Named(vpiClassDefn, By("top"), "C")));
}

TEST_F(ClassTypespecsOfARun, APackagesExtendsClauseFindsThePackagesTypedef) {
  Run("package pk;\n"
      "  typedef byte b_t;\n"
      "  class PB #(type T = int); endclass\n"
      "  class PD extends PB #(b_t); endclass\n"
      "endpackage\n"
      "module top;\n"
      "  pk::PD d = new;\n"
      "endmodule\n");
  vpiHandle b = Named(vpiTypedef, By("pk"), "b_t");
  ASSERT_NE(b, nullptr);
  EXPECT_EQ(VpiObjectOf(ExtendsRhs("pk", "PD", "T")), VpiObjectOf(b));
}

TEST_F(ClassTypespecsOfARun,
       AGenerateBlocksExtendsClauseFindsTheBlocksTypedef) {
  Run("module top;\n"
      "  typedef byte nib_t;\n"
      "  typedef int m_t;\n"
      "  class B #(type T = int, type U = int); endclass\n"
      "  if (1) begin : g\n"
      "    typedef bit [3:0] nib_t;\n"
      "    if (1) begin : h\n"
      "      class D extends B #(nib_t, m_t); endclass\n"
      "    end\n"
      "  end\n"
      "endmodule\n");
  vpiHandle nib = Named(vpiTypedef, By("top.g"), "nib_t");
  vpiHandle m = Named(vpiTypedef, By("top"), "m_t");
  ASSERT_NE(nib, nullptr);
  ASSERT_NE(m, nullptr);
  EXPECT_EQ(VpiObjectOf(ExtendsRhs("top.g.h", "D", "T")), VpiObjectOf(nib));
  EXPECT_EQ(VpiObjectOf(ExtendsRhs("top.g.h", "D", "U")), VpiObjectOf(m));
}

TEST_F(ClassTypespecsOfARun, ABuiltInClassReportsItsClassType) {
  Run(kSpecializations);
  const auto kTypeOf = [](const char* var) {
    return vpi_get(vpiClassType, vpi_handle(vpiClassTypespec,
                                            vpi_handle(vpiClassObj, By(var))));
  };
  EXPECT_EQ(kTypeOf("top.m"), vpiMailboxClass);
  EXPECT_EQ(kTypeOf("top.s"), vpiSemaphoreClass);
}

TEST_F(ClassTypespecsOfARun, TheTypespecAClassExtendsIsNoInternalScope) {
  Run(kSpecializations);
  vpiHandle d =
      vpi_handle(vpiClassTypespec, vpi_handle(vpiClassObj, By("top.d")));
  ASSERT_NE(d, nullptr);
  EXPECT_EQ(NamesOf(vpiInternalScope, d), (std::vector<std::string>{}));
}

TEST_F(ClassTypespecsOfARun, AnObjectOtherThanAClassTypespecHasNoClassType) {
  Run(kSpecializations);
  vpiHandle b = Named(vpiClassDefn, By("top"), "B");
  ASSERT_NE(b, nullptr);
  EXPECT_EQ(vpi_get(vpiClassType, b), vpiUndefined);
  EXPECT_EQ(vpi_get(vpiClassType, vpi_handle(vpiClassObj, By("top.m"))),
            vpiUndefined);
  EXPECT_EQ(vpi_get(vpiClassType, By("top")), vpiUndefined);
}

TEST(ClassObjTypespec, AClassWithNoDefnHasATypespecOfItsOwn) {
  SourceManager mgr;
  Arena arena;
  Scheduler scheduler{arena};
  GuardedDiagEngine diag{mgr};
  SimContext ctx{scheduler, arena, diag};
  ClassDecl decl;
  decl.name = "C";
  ClassTypeInfo type;
  type.name = "C";
  type.decl = &decl;
  ClassObject obj;
  obj.type = &type;
  std::vector<std::unique_ptr<VpiObject>> pool;
  std::deque<std::string> names;
  const VpiAttachBuild kBuild{[&pool] {
                                pool.push_back(std::make_unique<VpiObject>());
                                return pool.back().get();
                              },
                              VpiPoolKeeper(names), arena};
  const VpiClassCallSite kSite;
  const VpiClassObjDefn kOf{
      [](const ClassTypeInfo&) -> VpiObject* { return nullptr; },
      [&kSite](const VpiObject*) -> const VpiClassCallSite& { return kSite; }};
  VpiObject* made = VpiMakeClassObject(obj, kOf, {}, ctx, kBuild);
  ASSERT_FALSE(made->children.empty());
  const VpiObject* typespec = made->children.front();
  EXPECT_EQ(typespec->type, vpiClassTypespec);
  EXPECT_EQ(typespec->name, "C");
  EXPECT_TRUE(typespec->children.empty());
}

TEST(ClassObjTypespec, AnObjectMadeWithoutADesignHasNoClassDefn) {
  SourceManager mgr;
  Arena arena;
  Scheduler scheduler{arena};
  GuardedDiagEngine diag{mgr};
  SimContext ctx{scheduler, arena, diag};
  VpiContext vpi;
  const VpiContextInstallation kInstalled{vpi};
  vpi.Attach(ctx);
  ClassMember next;
  next.kind = ClassMemberKind::kProperty;
  next.name = "next";
  next.data_type.kind = DataTypeKind::kNamed;
  next.data_type.type_name = "C";
  ClassDecl decl;
  decl.name = "C";
  decl.members.push_back(&next);
  ClassTypeInfo declared;
  declared.name = "C";
  declared.decl = &decl;
  ClassTypeInfo undeclared;
  undeclared.name = "D";
  ctx.RegisterClassType("C", &declared);
  for (const ClassTypeInfo* type : {&declared, &undeclared}) {
    ClassObject& obj = ctx.AdoptClassObject(std::make_unique<ClassObject>());
    obj.type = type;
    Variable held;
    held.value = MakeLogic4VecVal(arena, 64, obj.handle);
    VpiObject var;
    var.type = vpiClassVar;
    var.var = &held;
    VpiHandle made = vpi.ClassObjectOf(var);
    ASSERT_NE(made, nullptr);
    vpiHandle typespec = vpi_handle(vpiClassTypespec, VpiHandleOf(made));
    ASSERT_NE(typespec, nullptr);
    EXPECT_EQ(std::string(vpi_get_str(vpiName, typespec)), type->name);
    EXPECT_EQ(vpi_handle(vpiClassDefn, typespec), nullptr);
    vpiHandle it = vpi_iterate(vpiVariables, VpiHandleOf(made));
    vpiHandle property = it == nullptr ? nullptr : vpi_scan(it);
    EXPECT_EQ(property == nullptr ? 0 : vpi_get(vpiType, property),
              type->decl == nullptr ? 0 : vpiClassVar);
  }
}

}  // namespace
}  // namespace delta
