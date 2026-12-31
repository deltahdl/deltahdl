#include <gtest/gtest.h>

#include <initializer_list>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(InterfaceClassInheritance, InterfaceExtendsInterface) {
  EXPECT_TRUE(
      ElabOk("interface class A;\n"
             "  pure virtual function void fa();\n"
             "endclass\n"
             "interface class B extends A;\n"
             "  pure virtual function void fb();\n"
             "endclass\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(InterfaceClassImplements, InterfaceImplementsInterfaceError) {
  ElabFixture f;
  ElaborateSrc(
      "interface class A;\n"
      "  pure virtual function void fa();\n"
      "endclass\n"
      "interface class B implements A;\n"
      "  pure virtual function void fb();\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "shall not use 'implements'",
                            4, "8.26.2"));
}

TEST(InterfaceClassImplements, InterfaceImplementsClassError) {
  ElabFixture f;
  ElaborateSrc(
      "class Base;\n"
      "endclass\n"
      "interface class IC implements Base;\n"
      "  pure virtual function void foo();\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "shall not use 'implements'",
                            3, "8.26.2"));
}

TEST(InterfaceClassImplements, InterfaceImplementsVirtualClassError) {
  ElabFixture f;
  ElaborateSrc(
      "virtual class VBase;\n"
      "  pure virtual function void bar();\n"
      "endclass\n"
      "interface class IC implements VBase;\n"
      "  pure virtual function void foo();\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "shall not use 'implements'",
                            4, "8.26.2"));
}

TEST(InterfaceClassInheritance, InterfaceExtendsClassError) {
  ElabFixture f;
  ElaborateSrc(
      "class Base;\n"
      "endclass\n"
      "interface class IC extends Base;\n"
      "  pure virtual function void foo();\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot extend non-interface class", 3, "8.26.2"));
}

TEST(ExtendsVsImplementsRestrictions, ClassExtendsInterfaceClassError) {
  ElabFixture f;
  ElaborateSrc(
      "interface class IC;\n"
      "  pure virtual function void foo();\n"
      "endclass\n"
      "class C extends IC;\n"
      "  virtual function void foo();\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot extend interface class", 4, "8.26.2"));
}

TEST(ExtendsAndImplements, ClassExtendsBaseImplementsInterface) {
  EXPECT_TRUE(
      ElabOk("interface class IC;\n"
             "  pure virtual function void foo();\n"
             "endclass\n"
             "class Base;\n"
             "endclass\n"
             "class Child extends Base implements IC;\n"
             "  virtual function void foo();\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(InterfaceClassImplements, SingleInterfaceImplementationOk) {
  EXPECT_TRUE(
      ElabOk("interface class IntfC;\n"
             "  pure virtual function void funcC();\n"
             "endclass\n"
             "class ClassA implements IntfC;\n"
             "  virtual function void funcC();\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(InterfaceClassImplements, ImplementsThroughAPackageIsThePackagesClass) {
  EXPECT_TRUE(
      ElabOk("package p;\n"
             "  interface class I; pure virtual function void g(); endclass\n"
             "endpackage\n"
             "module m;\n"
             "  interface class I; pure virtual function void f(); endclass\n"
             "  class C implements p::I;\n"
             "    virtual function void g(); endfunction\n"
             "  endclass\n"
             "endmodule\n"));
}

TEST(InterfaceClassImplements,
     ImplementsThroughAPackageNeedsThePackagesMethod) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n"
      "  interface class I; pure virtual function void g(); endclass\n"
      "endpackage\n"
      "module m;\n"
      "  interface class I; pure virtual function void f(); endclass\n"
      "  class C implements p::I;\n"
      "    virtual function void f(); endfunction\n"
      "  endclass\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "does not implement pure virtual method 'g'", 6,
                            "8.26"));
}

TEST(InterfaceClassImplements, ClassImplementsMultipleInterfaces) {
  EXPECT_TRUE(
      ElabOk("interface class A;\n"
             "  pure virtual function void fa();\n"
             "endclass\n"
             "interface class B;\n"
             "  pure virtual function void fb();\n"
             "endclass\n"
             "class C implements A, B;\n"
             "  virtual function void fa();\n"
             "  endfunction\n"
             "  virtual function void fb();\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(InterfaceClassImplements, InheritedMethodSatisfiesInterfaceOk) {
  EXPECT_TRUE(
      ElabOk("interface class IntfClass;\n"
             "  pure virtual function bit funcBase();\n"
             "  pure virtual function bit funcExt();\n"
             "endclass\n"
             "class BaseClass;\n"
             "  virtual function bit funcBase();\n"
             "    return 1;\n"
             "  endfunction\n"
             "endclass\n"
             "class ExtClass extends BaseClass implements IntfClass;\n"
             "  virtual function bit funcExt();\n"
             "    return 0;\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(InterfaceClassExtends, MultipleBaseInterfaceClasses) {
  EXPECT_TRUE(
      ElabOk("interface class PutImp;\n"
             "  pure virtual function void put();\n"
             "endclass\n"
             "interface class GetImp;\n"
             "  pure virtual function void get();\n"
             "endclass\n"
             "interface class PutGetIntf extends PutImp, GetImp;\n"
             "  pure virtual function void both();\n"
             "endclass\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(InterfaceClassImplements, NonVirtualMethodDoesNotSatisfyInterface) {
  ElabFixture f;
  ElaborateSrc(
      "interface class IC;\n"
      "  pure virtual function void foo();\n"
      "endclass\n"
      "class C implements IC;\n"
      "  function void foo();\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "does not implement pure virtual method", 4,
                            "8.26"));
}

TEST(InterfaceClassInheritance, InterfaceExtendsVirtualClassError) {
  ElabFixture f;
  ElaborateSrc(
      "virtual class VBase;\n"
      "  pure virtual function void foo();\n"
      "endclass\n"
      "interface class IC extends VBase;\n"
      "  pure virtual function void bar();\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot extend non-interface class", 4, "8.26.2"));
}

TEST(ExtendsVsImplementsRestrictions, VirtualClassExtendsInterfaceClassError) {
  ElabFixture f;
  ElaborateSrc(
      "interface class IC;\n"
      "  pure virtual function void foo();\n"
      "endclass\n"
      "virtual class VC extends IC;\n"
      "  pure virtual function void foo();\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot extend interface class", 4, "8.26.2"));
}

TEST(ExtendsVsImplementsRestrictions, ClassImplementsNonInterfaceError) {
  ElabFixture f;
  ElaborateSrc(
      "class Base;\n"
      "endclass\n"
      "class C implements Base;\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot implement non-interface class", 3,
                            "8.26.2"));
}

TEST(InterfaceClassImplements, VirtualClassImplementsInterfaceOk) {
  EXPECT_TRUE(
      ElabOk("interface class IC;\n"
             "  pure virtual function void foo();\n"
             "endclass\n"
             "virtual class VC implements IC;\n"
             "  pure virtual function void foo();\n"
             "endclass\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(ExtendsVsImplementsRestrictions, ClassImplementsVirtualClassError) {
  ElabFixture f;
  ElaborateSrc(
      "virtual class VBase;\n"
      "  pure virtual function void foo();\n"
      "endclass\n"
      "class C implements VBase;\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot implement non-interface class", 4,
                            "8.26.2"));
}

TEST(ExtendsVsImplementsRestrictions,
     ImplementsNonInterfaceReportsOnlyTheImplementsRule) {
  ElabFixture f;
  ElaborateSrc(
      "virtual class VBase;\n"
      "  pure virtual function void foo();\n"
      "endclass\n"
      "class C implements VBase;\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot implement non-interface class", 4,
                            "8.26.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
}

TEST(ExtendsVsImplementsRestrictions, VirtualClassImplementsNonInterfaceError) {
  ElabFixture f;
  ElaborateSrc(
      "class Base;\n"
      "endclass\n"
      "virtual class VC implements Base;\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot implement non-interface class", 3,
                            "8.26.2"));
}

TEST(InterfaceClassImplements, InheritedNonVirtualFromBaseDoesNotSatisfy) {
  ElabFixture f;
  ElaborateSrc(
      "interface class IC;\n"
      "  pure virtual function void f();\n"
      "endclass\n"
      "class BaseClass;\n"
      "  function void f();\n"
      "  endfunction\n"
      "endclass\n"
      "class ExtClass extends BaseClass implements IC;\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "does not implement pure virtual method", 8,
                            "8.26"));
}

TEST(InterfaceClassImplements,
     OwnVirtualOverrideHidesNonVirtualBaseAndSatisfies) {
  EXPECT_TRUE(
      ElabOk("interface class IC;\n"
             "  pure virtual function void f();\n"
             "endclass\n"
             "class BaseClass;\n"
             "  function void f();\n"
             "  endfunction\n"
             "endclass\n"
             "class ExtClass extends BaseClass implements IC;\n"
             "  virtual function void f();\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(InterfaceClassExtendsImplementsElaboration,
     EachForbiddenExtendsOrImplementsIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "interface class A; pure virtual function int fa(); endclass\n"
      "interface class B; pure virtual function int fb(); endclass\n"
      "class C; virtual function int fa(); return 1; endfunction endclass\n"
      "virtual class VC; endclass\n"
      "interface class X1 implements A; endclass\n"
      "interface class X2 extends C; endclass\n"
      "interface class X3 extends VC; endclass\n"
      "class X4 extends A; endclass\n"
      "class X5 implements C; endclass\n"
      "class X6 implements VC; endclass\n"
      "virtual class X7 extends A; endclass\n"
      "interface class X8 extends A, B; endclass\n"
      "class X9 extends C implements A, B; virtual function int fb(); return "
      "2; endfunction endclass\n"
      "virtual class X10 implements A, B; pure virtual function int fa(); pure "
      "virtual function int fb(); endclass\n"
      "interface class X11; endclass\n"
      "class X12 implements X11; endclass\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  for (const int kLine : {5}) {
    EXPECT_TRUE(
        ReportedError(diags, "shall not use 'implements'", kLine, "8.26.2"))
        << kLine;
  }
  for (const int kLine : {6, 7}) {
    EXPECT_TRUE(ReportedError(diags, "cannot extend non-interface class", kLine,
                              "8.26.2"))
        << kLine;
  }
  for (const int kLine : {8, 11}) {
    EXPECT_TRUE(
        ReportedError(diags, "cannot extend interface class", kLine, "8.26.2"))
        << kLine;
  }
  for (const int kLine : {9, 10}) {
    EXPECT_TRUE(ReportedError(diags, "cannot implement non-interface class",
                              kLine, "8.26.2"))
        << kLine;
  }
  for (const int kLine : {12, 13, 14, 16}) {
    EXPECT_FALSE(ErrorOnLine(diags, kLine)) << kLine;
  }
}

TEST(InterfaceClassInheritance, ASecondBaseThatIsAPlainClassIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "interface class A; endclass\n"
      "class K; endclass\n"
      "interface class X extends A, K; endclass\n"
      "module m; endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interface class 'X' cannot extend non-interface "
                            "class 'K'",
                            3, "8.26.2"));
}

TEST(InterfaceClassInheritance, ASecondBaseTwoPackagesDeclareIsAccepted) {
  EXPECT_TRUE(
      ElabOk("package p; interface class I; endclass endpackage\n"
             "package q; interface class I; endclass endpackage\n"
             "interface class A; endclass\n"
             "interface class X extends A, p::I; endclass\n"
             "module m; endmodule\n"));
}

TEST(InterfaceClassInheritance, APlainClassDeclaredLaterIsNoInterfaceClass) {
  ElabFixture f;
  ElaborateSrc(
      "interface class D extends X;\n"
      "endclass\n"
      "class X;\n"
      "endclass\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "interface class 'D' cannot extend non-interface class 'X'",
                    1, "8.26.2"));
}

}  // namespace
