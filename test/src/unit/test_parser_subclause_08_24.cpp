#include <gtest/gtest.h>

#include <initializer_list>

#include "fixture_parser.h"
#include "helpers_parser_verify.h"
#include "helpers_reported_error.h"
#include "parser/ast_class.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

using namespace delta;
namespace {

TEST(ClassParsing, OutOfBlockMethod) {
  auto r = Parse(
      "module m;\n"
      "  class test_cls;\n"
      "    int a;\n"
      "    extern function void test_method(int val);\n"
      "  endclass\n"
      "  function void test_cls::test_method(int val);\n"
      "    a = val;\n"
      "  endfunction\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  ASSERT_EQ(r.cu->modules.size(), 1u);
}

TEST(FunctionDeclParsing, FuncPrototypeExtern) {
  auto r = Parse(
      "interface ifc;\n"
      "  extern function int foo(input int x);\n"
      "endinterface\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->interfaces[0]->items[0];
  EXPECT_EQ(item->kind, ModuleItemKind::kFunctionDecl);
  EXPECT_TRUE(item->is_extern);
  EXPECT_EQ(item->name, "foo");
  EXPECT_EQ(item->return_type.kind, DataTypeKind::kInt);
}

TEST(OutOfBlockDeclParsing, FuncBodyMethodClassStored) {
  auto r = Parse(
      "class C;\n"
      "  extern function int foo();\n"
      "endclass\n"
      "function int C::foo();\n"
      "  return 42;\n"
      "endfunction\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);

  bool found = false;
  for (auto* item : r.cu->cu_items) {
    if (item->kind == ModuleItemKind::kFunctionDecl && item->name == "foo") {
      EXPECT_EQ(item->method_class, "C");
      found = true;
    }
  }
  EXPECT_TRUE(found);
}

TEST(FunctionDeclParsing, FuncBodyOutOfBlockConstructor) {
  auto r = Parse(
      "class C;\n"
      "  extern function new();\n"
      "endclass\n"
      "function C::new();\n"
      "endfunction\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(TaskDeclParsing, TaskBodyClassScopeWithPortList) {
  auto r = Parse(
      "class C;\n"
      "  extern task my_task(input int x);\n"
      "endclass\n"
      "task C::my_task(input int x);\n"
      "  $display(\"x=%0d\", x);\n"
      "endtask\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(OutOfBlockDeclParsing, TaskBodyMethodClassStored) {
  auto r = Parse(
      "class C;\n"
      "  extern task run();\n"
      "endclass\n"
      "task C::run();\n"
      "endtask\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  bool found = false;
  for (auto* item : r.cu->cu_items) {
    if (item->kind == ModuleItemKind::kTaskDecl && item->name == "run") {
      EXPECT_EQ(item->method_class, "C");
      found = true;
    }
  }
  EXPECT_TRUE(found);
}

TEST(OutOfBlockDeclParsing, RegularFuncNoMethodClass) {
  auto r = Parse(
      "function int bar();\n"
      "  return 0;\n"
      "endfunction\n");
  ASSERT_NE(r.cu, nullptr);
  bool found = false;
  for (auto* item : r.cu->cu_items) {
    if (item->kind == ModuleItemKind::kFunctionDecl && item->name == "bar") {
      EXPECT_TRUE(item->method_class.empty());
      found = true;
    }
  }
  EXPECT_TRUE(found);
}

TEST(OutOfBlockDeclParsing, ReturnTypeClassScopeResolution) {
  auto r = Parse(
      "class C;\n"
      "  typedef int T;\n"
      "  extern function T f();\n"
      "endclass\n"
      "function C::T C::f();\n"
      "  return 1;\n"
      "endfunction\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  bool found = false;
  for (auto* item : r.cu->cu_items) {
    if (item->kind == ModuleItemKind::kFunctionDecl && item->name == "f") {
      EXPECT_EQ(item->method_class, "C");
      found = true;
    }
  }
  EXPECT_TRUE(found);
}

TEST(OutOfBlockDeclParsing, ExternPrototypeNotStoredAsFuncBody) {
  auto r = Parse(
      "class C;\n"
      "  extern function int foo(int x);\n"
      "endclass\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* cls = r.cu->classes[0];
  ASSERT_NE(cls, nullptr);
  bool found = false;
  for (auto* m : cls->members) {
    if (m->kind == ClassMemberKind::kMethod && m->method &&
        m->method->name == "foo") {
      EXPECT_TRUE(m->method->is_extern);
      EXPECT_TRUE(m->method->func_body_stmts.empty());
      found = true;
    }
  }
  EXPECT_TRUE(found);
}

TEST(OutOfBlockDeclParsing, OutOfBlockDropsQualifiers) {
  auto r = Parse(
      "class Packet;\n"
      "  Packet next;\n"
      "  function Packet get_next();\n"
      "    get_next = next;\n"
      "  endfunction\n"
      "  extern protected virtual function int send(int value);\n"
      "endclass\n"
      "function int Packet::send(int value);\n"
      "  return value;\n"
      "endfunction\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  bool found = false;
  for (auto* item : r.cu->cu_items) {
    if (item->kind == ModuleItemKind::kFunctionDecl && item->name == "send") {
      EXPECT_EQ(item->method_class, "Packet");
      EXPECT_FALSE(item->is_extern);
      found = true;
    }
  }
  EXPECT_TRUE(found);
}

TEST(OutOfBlockDeclParsing, MultipleExternPrototypes) {
  auto r = Parse(
      "class C;\n"
      "  extern function int foo();\n"
      "  extern task bar();\n"
      "endclass\n"
      "function int C::foo();\n"
      "  return 0;\n"
      "endfunction\n"
      "task C::bar();\n"
      "endtask\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  int count = 0;
  for (auto* item : r.cu->cu_items) {
    if (!item->method_class.empty()) {
      EXPECT_EQ(item->method_class, "C");
      count++;
    }
  }
  EXPECT_EQ(count, 2);
}

TEST(OutOfBlockDeclParsing, OutOfBlockWithArguments) {
  auto r = Parse(
      "class C;\n"
      "  extern function int add(int a, int b);\n"
      "endclass\n"
      "function int C::add(int a, int b);\n"
      "  return a + b;\n"
      "endfunction\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  bool found = false;
  for (auto* item : r.cu->cu_items) {
    if (item->kind == ModuleItemKind::kFunctionDecl && item->name == "add") {
      EXPECT_EQ(item->method_class, "C");
      EXPECT_EQ(item->func_args.size(), 2u);
      found = true;
    }
  }
  EXPECT_TRUE(found);
}

TEST(OutOfBlockDeclParsing, RegularTaskNoMethodClass) {
  auto r = Parse(
      "task my_task();\n"
      "endtask\n");
  ASSERT_NE(r.cu, nullptr);
  bool found = false;
  for (auto* item : r.cu->cu_items) {
    if (item->kind == ModuleItemKind::kTaskDecl && item->name == "my_task") {
      EXPECT_TRUE(item->method_class.empty());
      found = true;
    }
  }
  EXPECT_TRUE(found);
}

TEST(OutOfBlockDeclParsing, BodyReadsTheClassTypedefAsAType) {
  auto r = Parse(
      "class C;\n"
      "  typedef struct { int a; } pair_t;\n"
      "  extern function void f();\n"
      "endclass\n"
      "function void C::f();\n"
      "  pair_t p;\n"
      "  p.a = 1;\n"
      "endfunction\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* f = FindItemByName(r.cu->cu_items, "f");
  ASSERT_NE(f, nullptr);
  ASSERT_EQ(f->func_body_stmts.size(), 2u);
  EXPECT_EQ(f->func_body_stmts[0]->kind, StmtKind::kVarDecl);
  EXPECT_EQ(f->func_body_stmts[0]->var_name, "p");
  EXPECT_EQ(f->func_body_stmts[0]->var_decl_type.kind, DataTypeKind::kNamed);
  EXPECT_EQ(f->func_body_stmts[0]->var_decl_type.type_name, "pair_t");
}

TEST(OutOfBlockDeclParsing, ArgumentListReadsTheClassTypedefAsAType) {
  auto r = Parse(
      "class C;\n"
      "  typedef struct { int a; } pair_t;\n"
      "  extern function int g(pair_t p);\n"
      "endclass\n"
      "function int C::g(pair_t p);\n"
      "  return p.a;\n"
      "endfunction\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* g = FindItemByName(r.cu->cu_items, "g");
  ASSERT_NE(g, nullptr);
  ASSERT_EQ(g->func_args.size(), 1u);
  EXPECT_EQ(g->func_args[0].name, "p");
  EXPECT_EQ(g->func_args[0].data_type.kind, DataTypeKind::kNamed);
  EXPECT_EQ(g->func_args[0].data_type.type_name, "pair_t");
}

TEST(OutOfBlockDeclParsing, TaskBodyReadsTheClassTypedefAsAType) {
  auto r = Parse(
      "class C;\n"
      "  typedef struct { int a; } pair_t;\n"
      "  extern task t(pair_t q);\n"
      "endclass\n"
      "task C::t(pair_t q);\n"
      "  pair_t p;\n"
      "  p = q;\n"
      "endtask\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* t = FindItemByName(r.cu->cu_items, "t");
  ASSERT_NE(t, nullptr);
  ASSERT_EQ(t->func_args.size(), 1u);
  EXPECT_EQ(t->func_args[0].data_type.type_name, "pair_t");
  ASSERT_EQ(t->func_body_stmts.size(), 2u);
  EXPECT_EQ(t->func_body_stmts[0]->kind, StmtKind::kVarDecl);
  EXPECT_EQ(t->func_body_stmts[0]->var_decl_type.type_name, "pair_t");
}

TEST(OutOfBlockDeclParsing, ClassTypedefLeavesWithTheMethod) {
  auto r = Parse(
      "class C;\n"
      "  typedef struct { int a; } pair_t;\n"
      "  extern function void f();\n"
      "endclass\n"
      "function void C::f();\n"
      "  pair_t p;\n"
      "endfunction\n"
      "localparam pair_t = 1;\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = FindItemByName(r.cu->cu_items, "pair_t");
  ASSERT_NE(item, nullptr);
  EXPECT_EQ(item->kind, ModuleItemKind::kParamDecl);
  EXPECT_EQ(item->data_type.kind, DataTypeKind::kImplicit);
}

TEST(OutOfBlockDeclParsing, QualifiersRepeatedOutOfBlockAreRefused) {
  auto r = Parse(
      "class C;\n"
      "  extern protected virtual function int f();\n"
      "  extern static function int g();\n"
      "endclass\n"
      "protected function int C::f(); return 1; endfunction\n"
      "static function int C::g(); return 1; endfunction\n"
      "module m; endmodule\n");
  const auto& diags = r.diags;
  EXPECT_TRUE(
      ReportedError(diags, "expected top-level declaration", 5, "3.12.1"));
  EXPECT_TRUE(ReportedError(diags, "requires the 'var' keyword", 6, "6.8"));
}

TEST(OutOfBlockDeclParsing, PrototypeSeesNoClassTypeDeclaredAfterIt) {
  auto r = Parse(
      "class C;\n"
      "  extern function void f(T x);\n"
      "  typedef real T;\n"
      "endclass\n"
      "function void C::f(T x); endfunction\n"
      "module m; endmodule\n");
  const auto& diags = r.diags;
  EXPECT_TRUE(ReportedError(diags, "expected ')', got identifier", 2, "13.3"));
}

TEST(OutOfBlockDeclParsing, BareClassLocalReturnTypeIsRefused) {
  auto r = Parse(
      "class C;\n"
      "  typedef int T;\n"
      "  typedef struct { int a; } S;\n"
      "  typedef enum {A, B} E;\n"
      "  class N; endclass\n"
      "  extern function T f();\n"
      "  extern function S g();\n"
      "  extern function N h();\n"
      "  extern function E e();\n"
      "endclass\n"
      "function T C::f(); return 1; endfunction\n"
      "function S C::g(); return '{a: 1}; endfunction\n"
      "function N C::h(); return null; endfunction\n"
      "function E C::e(); return A; endfunction\n"
      "package p;\n"
      "  class PC; typedef byte U; extern function U u(); endclass\n"
      "  function U PC::u(); return 1; endfunction\n"
      "endpackage\n"
      "module m;\n"
      "  class MC; typedef byte U; extern function U u(); endclass\n"
      "  function U MC::u(); return 1; endfunction\n"
      "endmodule\n");
  const auto& diags = r.diags;
  for (const int kLine : {11, 12, 13, 14, 17, 21}) {
    EXPECT_TRUE(
        ReportedError(diags, "expected ';', got identifier", kLine, "13.4"))
        << kLine;
  }
}

TEST(ClassParsing, AClassScopeWithoutAMethodNameIsReported) {
  auto r = Parse(
      "class C;\n"
      "  extern function void f();\n"
      "endclass\n"
      "function C::(); endfunction\n");
  EXPECT_TRUE(ReportedError(r.diags, "expected identifier", 4, "8.24"));
}

}  // namespace
