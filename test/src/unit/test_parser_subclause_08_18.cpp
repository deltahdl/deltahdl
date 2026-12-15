#include <gtest/gtest.h>

#include <initializer_list>

#include "fixture_parser.h"
#include "helpers_reported_error.h"
#include "parser/ast_class.h"

using namespace delta;

namespace {

TEST(DataHidingParsing, ClassWithQualifiersLocalProtected) {
  auto r = Parse(
      "class MyClass;\n"
      "  local int secret;\n"
      "  protected int hidden;\n"
      "  static int shared;\n"
      "  rand int random_val;\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  ASSERT_EQ(r.cu->classes.size(), 1u);
  auto* cls = r.cu->classes[0];
  ASSERT_GE(cls->members.size(), 4u);
  EXPECT_TRUE(cls->members[0]->is_local);
  EXPECT_TRUE(cls->members[1]->is_protected);
}

TEST(DataHidingParsing, LocalAndProtectedError) {
  auto r = Parse(
      "class Packet;\n"
      "  local protected int x;\n"
      "endclass\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "cannot combine 'local' and 'protected' qualifiers", 2, "8.3"));
}

TEST(DataHidingParsing, DuplicateLocalError) {
  auto r = Parse(
      "class Packet;\n"
      "  local local int x;\n"
      "endclass\n");
  EXPECT_TRUE(ReportedError(r.diags, "duplicate 'local' qualifier", 2, "8.3"));
}

TEST(DataHidingParsing, DuplicateProtectedError) {
  auto r = Parse(
      "class Packet;\n"
      "  protected protected int x;\n"
      "endclass\n");
  EXPECT_TRUE(
      ReportedError(r.diags, "duplicate 'protected' qualifier", 2, "8.3"));
}

TEST(DataHidingParsing, LocalAccessSameClassParses) {
  EXPECT_TRUE(
      ParseOk("class Packet;\n"
              "  local integer i;\n"
              "  function integer compare(Packet other);\n"
              "    compare = (this.i == other.i);\n"
              "  endfunction\n"
              "endclass\n"));
}

TEST(DataHidingParsing, ProtectedMethodInDerived) {
  EXPECT_TRUE(
      ParseOk("class Base;\n"
              "  protected function int secret();\n"
              "    return 42;\n"
              "  endfunction\n"
              "endclass\n"
              "class Derived extends Base;\n"
              "  function int get_secret();\n"
              "    return secret();\n"
              "  endfunction\n"
              "endclass\n"));
}

TEST(DataHidingParsing, UnqualifiedMembersPublic) {
  auto r = Parse(
      "class Packet;\n"
      "  int x;\n"
      "  function void f(); endfunction\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  ASSERT_GE(r.cu->classes[0]->members.size(), 2u);
  EXPECT_FALSE(r.cu->classes[0]->members[0]->is_local);
  EXPECT_FALSE(r.cu->classes[0]->members[0]->is_protected);
}

TEST(DataHidingParsing, ClassQualifierCombinations) {
  auto r = Parse(
      "class C;\n"
      "  static local int a;\n"
      "  protected rand int b;\n"
      "  virtual function void v_fn(); endfunction\n"
      "endclass\n");
  ASSERT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->classes.size(), 1u);
  auto& members = r.cu->classes[0]->members;
  ASSERT_EQ(members.size(), 3u);
  EXPECT_TRUE(members[0]->is_static);
  EXPECT_TRUE(members[0]->is_local);
  EXPECT_TRUE(members[1]->is_protected);
  EXPECT_TRUE(members[1]->is_rand);
  EXPECT_TRUE(members[2]->is_virtual);
}

TEST(DataHidingParsing, ErrorDuplicateVirtual) {
  auto r = Parse(
      "class C;\n"
      "  virtual virtual function void f(); endfunction\n"
      "endclass\n");
  EXPECT_TRUE(
      ReportedError(r.diags, "duplicate 'virtual' qualifier", 2, "8.3"));
}

TEST(DataHidingParsing, ConstProtectedProperty) {
  auto r = Parse(
      "class C;\n"
      "  const protected int X = 10;\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* m = r.cu->classes[0]->members[0];
  EXPECT_TRUE(m->is_const);
  EXPECT_TRUE(m->is_protected);
}

TEST(DataHidingParsing, ProtectedConstProperty) {
  auto r = Parse(
      "class C;\n"
      "  protected const int X = 10;\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* m = r.cu->classes[0]->members[0];
  EXPECT_TRUE(m->is_const);
  EXPECT_TRUE(m->is_protected);
}

TEST(DataHidingParsing, ConstLocalProperty) {
  auto r = Parse(
      "class C;\n"
      "  const local int Y = 20;\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* m = r.cu->classes[0]->members[0];
  EXPECT_TRUE(m->is_const);
  EXPECT_TRUE(m->is_local);
}

TEST(DataHidingParsing, RandProtectedProperty) {
  auto r = Parse(
      "class C;\n"
      "  rand protected int x;\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* m = r.cu->classes[0]->members[0];
  EXPECT_TRUE(m->is_rand);
  EXPECT_TRUE(m->is_protected);
}

TEST(DataHidingParsing, PureVirtualProtectedMethodPrototype) {
  auto r = Parse(
      "class C;\n"
      "  pure virtual protected function void work();\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* m = r.cu->classes[0]->members[0];
  EXPECT_TRUE(m->is_protected);
}

TEST(DataHidingParsing, ProtectedMethodFunction) {
  auto r = Parse(
      "class C;\n"
      "  protected function void work();\n"
      "  endfunction\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* m = r.cu->classes[0]->members[0];
  EXPECT_EQ(m->kind, ClassMemberKind::kMethod);
  EXPECT_TRUE(m->is_protected);
}

TEST(DataHidingParsing, ProtectedMethodTask) {
  auto r = Parse(
      "class C;\n"
      "  protected task run();\n"
      "  endtask\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* m = r.cu->classes[0]->members[0];
  EXPECT_EQ(m->kind, ClassMemberKind::kMethod);
  EXPECT_TRUE(m->is_protected);
}

TEST(DataHidingParsing, LocalMethodFunction) {
  auto r = Parse(
      "class C;\n"
      "  local function void secret();\n"
      "  endfunction\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* m = r.cu->classes[0]->members[0];
  EXPECT_EQ(m->kind, ClassMemberKind::kMethod);
  EXPECT_TRUE(m->is_local);
}

TEST(DataHidingParsing, LocalMethodTask) {
  auto r = Parse(
      "class C;\n"
      "  local task secret_task();\n"
      "  endtask\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* m = r.cu->classes[0]->members[0];
  EXPECT_EQ(m->kind, ClassMemberKind::kMethod);
  EXPECT_TRUE(m->is_local);
}

TEST(DataHidingParsing, ConstructorLocalQualifierLegal) {
  EXPECT_TRUE(
      ParseOk("class C;\n"
              "  local function new();\n"
              "  endfunction\n"
              "endclass\n"));
}

TEST(DataHidingParsing, ConstructorProtectedQualifierLegal) {
  EXPECT_TRUE(
      ParseOk("class C;\n"
              "  protected function new(int x);\n"
              "  endfunction\n"
              "endclass\n"));
}

TEST(DataHidingParsing, ExternProtectedMethodPrototype) {
  auto r = Parse(
      "class C;\n"
      "  extern protected function void compute();\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* m = r.cu->classes[0]->members[0];
  EXPECT_TRUE(m->is_protected);
  EXPECT_TRUE(m->method->is_extern);
}

TEST(DataHidingParsing, ExternLocalMethodPrototype) {
  auto r = Parse(
      "class C;\n"
      "  extern local task do_work();\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* m = r.cu->classes[0]->members[0];
  EXPECT_TRUE(m->is_local);
  EXPECT_TRUE(m->method->is_extern);
}

TEST(DataHidingParsing, ProtectedLocalError) {
  auto r = Parse(
      "class Packet;\n"
      "  protected local int x;\n"
      "endclass\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "cannot combine 'local' and 'protected' qualifiers", 2, "8.3"));
}

TEST(DataHidingParsing, DuplicateConstError) {
  auto r = Parse(
      "class C;\n"
      "  const const int X = 1;\n"
      "endclass\n");
  EXPECT_TRUE(ReportedError(r.diags, "duplicate 'const' qualifier", 2, "8.3"));
}

TEST(DataHidingParsing, ClassParametersArePublic) {
  auto r = Parse(
      "class C;\n"
      "  parameter int N = 8;\n"
      "  localparam int M = 16;\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->classes.size(), 1u);
  ASSERT_GE(r.cu->classes[0]->members.size(), 2u);
  auto* p = r.cu->classes[0]->members[0];
  auto* lp = r.cu->classes[0]->members[1];
  EXPECT_FALSE(p->is_local);
  EXPECT_FALSE(p->is_protected);
  EXPECT_FALSE(lp->is_local);
  EXPECT_FALSE(lp->is_protected);
}

TEST(DataHidingParsing, PureVirtualLocalMethodPrototype) {
  auto r = Parse(
      "class C;\n"
      "  pure virtual local function void secret();\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* m = r.cu->classes[0]->members[0];
  EXPECT_TRUE(m->is_virtual);
  EXPECT_TRUE(m->is_local);
}

TEST(DataHidingParsing,
     DISABLED_RepeatedOrConflictingModifierIsReportedUnderTheHidingRule) {
  auto r = Parse(
      "package pk;\n"
      "  class P; local local int a; endclass\n"
      "endpackage\n"
      "class C;\n"
      "  protected local int b;\n"
      "  local protected function void f(); endfunction\n"
      "  virtual virtual task t(); endtask\n"
      "  const const int c = 1;\n"
      "  extern local local function void g();\n"
      "  protected protected function new(); endfunction\n"
      "  pure virtual local local function void h();\n"
      "  local const local int d = 2;\n"
      "  protected virtual protected function void k(); endfunction\n"
      "endclass\n"
      "program pg;\n"
      "  class G; virtual local virtual function void f(); endfunction "
      "endclass\n"
      "endprogram\n"
      "interface ifc;\n"
      "  class I; const protected const int e = 3; endclass\n"
      "endinterface\n"
      "module m;\n"
      "  class M; local protected task t(); endtask endclass\n"
      "endmodule\n");
  const char* const kBoth = "cannot combine 'local' and 'protected' qualifiers";
  for (const int kLine : {5, 6, 22}) {
    EXPECT_TRUE(ReportedError(r.diags, kBoth, kLine, "8.18")) << kLine;
  }
  for (const int kLine : {2, 9, 11, 12}) {
    EXPECT_TRUE(
        ReportedError(r.diags, "duplicate 'local' qualifier", kLine, "8.18"))
        << kLine;
  }
  for (const int kLine : {10, 13}) {
    EXPECT_TRUE(ReportedError(r.diags, "duplicate 'protected' qualifier", kLine,
                              "8.18"))
        << kLine;
  }
  for (const int kLine : {7, 16}) {
    EXPECT_TRUE(
        ReportedError(r.diags, "duplicate 'virtual' qualifier", kLine, "8.18"))
        << kLine;
  }
  for (const int kLine : {8, 19}) {
    EXPECT_TRUE(
        ReportedError(r.diags, "duplicate 'const' qualifier", kLine, "8.18"))
        << kLine;
  }
}

TEST(DataHidingParsing, ModifiersInAnyOrderOnceEachAreAccepted) {
  EXPECT_TRUE(
      ParseOk("package pk;\n"
              "  class P; const local int a = 1; local const int b = 2; "
              "endclass\n"
              "endpackage\n"
              "virtual class C;\n"
              "  virtual protected function void a(); endfunction\n"
              "  protected virtual function void b(); endfunction\n"
              "  local static int e;\n"
              "  static local int f;\n"
              "  extern protected virtual function void g();\n"
              "  virtual local task t(); endtask\n"
              "  pure virtual protected function void h();\n"
              "endclass\n"
              "program pg;\n"
              "  class G; local virtual function void f(); endfunction "
              "endclass\n"
              "endprogram\n"
              "interface ifc;\n"
              "  class I; protected const int e = 3; endclass\n"
              "endinterface\n"
              "module m;\n"
              "  class M; protected function new(); endfunction endclass\n"
              "endmodule\n"));
}

}  // namespace
