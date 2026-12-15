#include <gtest/gtest.h>

#include <initializer_list>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(DataHidingElaboration, PublicMemberAccessOk) {
  EXPECT_TRUE(
      ElabOk("class Packet;\n"
             "  int x;\n"
             "endclass\n"
             "module m;\n"
             "  initial begin\n"
             "    Packet p;\n"
             "    p = new;\n"
             "    p.x = 1;\n"
             "  end\n"
             "endmodule\n"));
}

TEST(DataHidingElaboration, LocalMemberAccessError) {
  ElabFixture f;
  ElaborateSrc(
      "class Packet;\n"
      "  local int secret;\n"
      "endclass\n"
      "module m;\n"
      "  initial begin\n"
      "    Packet p;\n"
      "    p = new;\n"
      "    p.secret = 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot access local member from outside its class",
                            8, "8.18"));
}

TEST(DataHidingElaboration, ProtectedMemberAccessError) {
  ElabFixture f;
  ElaborateSrc(
      "class Packet;\n"
      "  protected int hidden;\n"
      "endclass\n"
      "module m;\n"
      "  initial begin\n"
      "    Packet p;\n"
      "    p = new;\n"
      "    p.hidden = 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot access protected member from outside", 8,
                            "8.18"));
}

TEST(DataHidingElaboration, LocalMethodAccessError) {
  ElabFixture f;
  ElaborateSrc(
      "class Packet;\n"
      "  local function int get_id();\n"
      "    return 0;\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  initial begin\n"
      "    Packet p;\n"
      "    p = new;\n"
      "    p.get_id();\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot access local member from outside its class",
                            10, "8.18"));
}

TEST(DataHidingElaboration, PublicMethodAccessOk) {
  EXPECT_TRUE(
      ElabOk("class Packet;\n"
             "  function void show(); endfunction\n"
             "endclass\n"
             "module m;\n"
             "  initial begin\n"
             "    Packet p;\n"
             "    p = new;\n"
             "    p.show();\n"
             "  end\n"
             "endmodule\n"));
}

TEST(DataHidingElaboration, ProtectedMethodAccessError) {
  ElabFixture f;
  ElaborateSrc(
      "class Packet;\n"
      "  protected function void secret(); endfunction\n"
      "endclass\n"
      "module m;\n"
      "  initial begin\n"
      "    Packet p;\n"
      "    p = new;\n"
      "    p.secret();\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot access protected member from outside", 8,
                            "8.18"));
}

TEST(DataHidingElaboration, ConstructorLocalAllowed) {
  EXPECT_TRUE(
      ElabOk("class C;\n"
             "  local function new();\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "  C c;\n"
             "endmodule\n"));
}

TEST(DataHidingElaboration, ConstructorProtectedAllowed) {
  EXPECT_TRUE(
      ElabOk("class C;\n"
             "  protected function new(int x);\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "  C c;\n"
             "endmodule\n"));
}

TEST(DataHidingElaboration, LocalNotVisibleViaDerivedHandle) {
  ElabFixture f;
  ElaborateSrc(
      "class Base;\n"
      "  local int secret;\n"
      "endclass\n"
      "class Derived extends Base;\n"
      "endclass\n"
      "module m;\n"
      "  initial begin\n"
      "    Derived d;\n"
      "    d = new;\n"
      "    d.secret = 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot access local member from outside its class",
                            10, "8.18"));
}

TEST(DataHidingElaboration, ProtectedAccessibleInSubclassMethod) {
  EXPECT_TRUE(
      ElabOk("class Base;\n"
             "  protected int hidden;\n"
             "endclass\n"
             "class Derived extends Base;\n"
             "  function int read_hidden();\n"
             "    return hidden;\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "  Derived d;\n"
             "endmodule\n"));
}

TEST(DataHidingElaboration, ProtectedMethodAccessibleInSubclassMethod) {
  EXPECT_TRUE(
      ElabOk("class Base;\n"
             "  protected function int secret();\n"
             "    return 7;\n"
             "  endfunction\n"
             "endclass\n"
             "class Derived extends Base;\n"
             "  function int reveal();\n"
             "    return secret();\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "  Derived d;\n"
             "endmodule\n"));
}

TEST(DataHidingElaboration, SameClassInstanceLocalAccessOk) {
  EXPECT_TRUE(
      ElabOk("class Packet;\n"
             "  local int i;\n"
             "  function int compare(Packet other);\n"
             "    return (this.i == other.i);\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "  Packet p;\n"
             "endmodule\n"));
}

TEST(DataHidingElaboration, SameClassInstanceProtectedAccessOk) {
  EXPECT_TRUE(
      ElabOk("class Packet;\n"
             "  protected int i;\n"
             "  function int compare(Packet other);\n"
             "    return (this.i == other.i);\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "  Packet p;\n"
             "endmodule\n"));
}

TEST(DataHidingElaboration, LocalMemberAccessInAForkArmIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class Packet;\n"
      "  local int secret;\n"
      "endclass\n"
      "module m;\n"
      "  Packet p;\n"
      "  initial fork\n"
      "    p.secret = 1;\n"
      "  join\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot access local member from outside its class",
                            7, "8.18"));
}

TEST(DataHidingElaboration, HandleRedeclaredInAForkArmChangesTheClassChecked) {
  EXPECT_TRUE(
      ElabOk("class Packet;\n"
             "  local int secret;\n"
             "endclass\n"
             "class Open;\n"
             "  int secret;\n"
             "endclass\n"
             "module m;\n"
             "  Packet p;\n"
             "  initial fork\n"
             "    Open p;\n"
             "    p.secret = 1;\n"
             "  join\n"
             "endmodule\n"));
}

TEST(DataHidingElaboration, LocalMemberAccessInAForInitializationIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class Packet;\n"
      "  local int secret;\n"
      "endclass\n"
      "module m;\n"
      "  Packet p;\n"
      "  int i;\n"
      "  initial for (p.secret = 0; i < 2; i = i + 1) ;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot access local member from outside its class",
                            7, "8.18"));
}

TEST(DataHidingElaboration, LocalMemberAccessInAForStepIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class Packet;\n"
      "  local int secret;\n"
      "endclass\n"
      "module m;\n"
      "  Packet p;\n"
      "  int i;\n"
      "  initial for (i = 0; i < 2; p.secret = 1) ;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot access local member from outside its class",
                            7, "8.18"));
}

TEST(DataHidingElaboration, LocalMemberAccessInAnAssertionPassStmtIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class Packet;\n"
      "  local int secret;\n"
      "endclass\n"
      "module m;\n"
      "  Packet p;\n"
      "  initial assert (1) p.secret = 1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot access local member from outside its class",
                            6, "8.18"));
}

TEST(DataHidingElaboration,
     HandleRedeclaredInAnAssertionPassStmtChangesTheClassChecked) {
  EXPECT_TRUE(
      ElabOk("class Packet;\n"
             "  local int secret;\n"
             "endclass\n"
             "class Open;\n"
             "  int secret;\n"
             "endclass\n"
             "module m;\n"
             "  Packet p;\n"
             "  initial assert (1) begin\n"
             "    Open p;\n"
             "    p.secret = 1;\n"
             "  end\n"
             "endmodule\n"));
}

TEST(DataHidingElaboration, LocalMemberAccessInAnAssertionFailStmtIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class Packet;\n"
      "  local int secret;\n"
      "endclass\n"
      "module m;\n"
      "  Packet p;\n"
      "  initial assert (1) else p.secret = 1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot access local member from outside its class",
                            6, "8.18"));
}

TEST(DataHidingElaboration,
     HandleRedeclaredInAnAssertionFailStmtChangesTheClassChecked) {
  EXPECT_TRUE(
      ElabOk("class Packet;\n"
             "  local int secret;\n"
             "endclass\n"
             "class Open;\n"
             "  int secret;\n"
             "endclass\n"
             "module m;\n"
             "  Packet p;\n"
             "  initial assert (1) else begin\n"
             "    Open p;\n"
             "    p.secret = 1;\n"
             "  end\n"
             "endmodule\n"));
}

TEST(DataHidingElaboration, LocalMemberAccessInARandcaseItemIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class Packet;\n"
      "  local int secret;\n"
      "endclass\n"
      "module m;\n"
      "  Packet p;\n"
      "  initial begin\n"
      "    randcase\n"
      "      1 : p.secret = 1;\n"
      "    endcase\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot access local member from outside its class",
                            8, "8.18"));
}

TEST(DataHidingElaboration,
     HandleRedeclaredInARandcaseItemChangesTheClassChecked) {
  EXPECT_TRUE(
      ElabOk("class Packet;\n"
             "  local int secret;\n"
             "endclass\n"
             "class Open;\n"
             "  int secret;\n"
             "endclass\n"
             "module m;\n"
             "  Packet p;\n"
             "  initial begin\n"
             "    randcase\n"
             "      1 : begin\n"
             "        Open p;\n"
             "        p.secret = 1;\n"
             "      end\n"
             "    endcase\n"
             "  end\n"
             "endmodule\n"));
}

TEST(DataHidingElaboration,
     LocalMemberAccessInARandsequenceCodeBlockIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class Packet;\n"
      "  local int secret;\n"
      "endclass\n"
      "module m;\n"
      "  Packet p;\n"
      "  initial begin\n"
      "    randsequence(main)\n"
      "      main : { p.secret = 1; };\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot access local member from outside its class",
                            8, "8.18"));
}

TEST(DataHidingElaboration,
     HandleRedeclaredInARandsequenceCodeBlockChangesTheClassChecked) {
  EXPECT_TRUE(
      ElabOk("class Packet;\n"
             "  local int secret;\n"
             "endclass\n"
             "class Open;\n"
             "  int secret;\n"
             "endclass\n"
             "module m;\n"
             "  Packet p;\n"
             "  initial begin\n"
             "    randsequence(main)\n"
             "      main : { Open p; p.secret = 1; };\n"
             "    endsequence\n"
             "  end\n"
             "endmodule\n"));
}

TEST(DataHidingElaboration, ABlockLocalHandleDoesNotRebindTheNameAfterIt) {
  ElabFixture f;
  ElaborateSrc(
      "class Packet;\n"
      "  local int secret;\n"
      "endclass\n"
      "class Open;\n"
      "  int secret;\n"
      "endclass\n"
      "module m;\n"
      "  Packet p;\n"
      "  initial begin\n"
      "    Open p;\n"
      "    p.secret = 1;\n"
      "  end\n"
      "  initial p.secret = 2;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot access local member from outside its class",
                            13, "8.18"));
}

TEST(DataHidingElaboration, ABlockLocalHandleDoesNotEarnTheNameAReport) {
  ElabFixture f;
  ElaborateSrc(
      "class Packet;\n"
      "  local int secret;\n"
      "endclass\n"
      "class Open;\n"
      "  int secret;\n"
      "endclass\n"
      "module m;\n"
      "  Open p;\n"
      "  initial begin\n"
      "    Packet p;\n"
      "  end\n"
      "  initial p.secret = 2;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DataHidingElaboration, SiblingBlocksBindTheSameNameSeparately) {
  ElabFixture f;
  ElaborateSrc(
      "class Packet;\n"
      "  local int secret;\n"
      "endclass\n"
      "class Open;\n"
      "  int secret;\n"
      "endclass\n"
      "module m;\n"
      "  initial begin\n"
      "    Open p;\n"
      "    p.secret = 1;\n"
      "  end\n"
      "  initial begin\n"
      "    Packet p;\n"
      "    p.secret = 2;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot access local member from outside its class",
                            14, "8.18"));
  EXPECT_EQ(f.diag.Diagnostics().size(), 1u);
}

std::string StaticHandleClassSrc(const std::string& k_decl,
                                 const std::string& handle_decl) {
  return "class C;\n  " + k_decl + "\n  " + handle_decl + "\nendclass\n";
}

std::string StaticHandleModuleSrc(const std::string& stmt) {
  return "module m;\n  int x;\n  C c;\n  initial " + stmt + "\nendmodule\n";
}

void ExpectScopedAccessReported(const std::string& src,
                                std::string_view message) {
  ElabFixture f;
  ElaborateSrc(src, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message,
                            LineHolding(src, "initial"), "8.18"));
}

TEST(ScopedStaticHandleHiding, LocalMemberBehindTheStaticHandleIsReported) {
  ExpectScopedAccessReported(
      StaticHandleClassSrc("local int k = 9;", "static C m_inst;") +
          StaticHandleModuleSrc("x = C::m_inst.k;"),
      "cannot access local member from outside its class");
}

TEST(ScopedStaticHandleHiding, ProtectedMemberBehindTheStaticHandleIsReported) {
  ExpectScopedAccessReported(
      StaticHandleClassSrc("protected int k = 9;", "static C m_inst;") +
          StaticHandleModuleSrc("x = C::m_inst.k;"),
      "cannot access protected member from outside its class hierarchy");
}

std::string PackageStaticHandleSrc(const std::string& class_src,
                                   const std::string& stmt) {
  return "package p;\n" + class_src +
         "endpackage\nmodule m;\n  int x;\n  initial " + stmt + "\nendmodule\n";
}

TEST(ScopedStaticHandleHiding,
     LocalMemberBehindThePackageClassStaticHandleIsReported) {
  ExpectScopedAccessReported(
      PackageStaticHandleSrc(
          StaticHandleClassSrc("local int k = 9;", "static C m_inst;"),
          "x = p::C::m_inst.k;"),
      "cannot access local member from outside its class");
}

TEST(ScopedStaticHandleHiding, LocalStaticHandleNamedByTheClassIsReported) {
  ExpectScopedAccessReported(
      StaticHandleClassSrc("int k = 9;", "static local C m_inst;") +
          StaticHandleModuleSrc("c = C::m_inst;"),
      "cannot access local member from outside its class");
}

TEST(ScopedStaticHandleHiding, PublicMemberBehindThePublicStaticHandleIsOk) {
  EXPECT_TRUE(ElabOk(StaticHandleClassSrc("int k = 9;", "static C m_inst;") +
                     StaticHandleModuleSrc("x = C::m_inst.k;")));
}

std::string NestedStaticHandleClassSrc(const std::string& k_decl,
                                       const std::string& handle_decl) {
  return "class Outer;\n  class Inner;\n    " + k_decl + "\n    " +
         handle_decl + "\n  endclass\nendclass\n";
}

std::string NestedStaticHandleModuleSrc(const std::string& stmt) {
  return "module m;\n  int x;\n  Outer::Inner c;\n  initial " + stmt +
         "\nendmodule\n";
}

TEST(NestedStaticHandleHiding, LocalMemberBehindTheStaticHandleIsReported) {
  ExpectScopedAccessReported(
      NestedStaticHandleClassSrc("local int k = 9;", "static Inner m_inst;") +
          NestedStaticHandleModuleSrc("x = Outer::Inner::m_inst.k;"),
      "cannot access local member from outside its class");
}

TEST(NestedStaticHandleHiding, LocalStaticHandleNamedByTheClassIsReported) {
  ExpectScopedAccessReported(
      NestedStaticHandleClassSrc("int k = 9;", "static local Inner m_inst;") +
          NestedStaticHandleModuleSrc("c = Outer::Inner::m_inst;"),
      "cannot access local member from outside its class");
}

TEST(NestedStaticHandleHiding,
     LocalMemberBehindThePackageClassStaticHandleIsReported) {
  ExpectScopedAccessReported(
      PackageStaticHandleSrc(NestedStaticHandleClassSrc("local int k = 9;",
                                                        "static Inner m_inst;"),
                             "x = p::Outer::Inner::m_inst.k;"),
      "cannot access local member from outside its class");
}

TEST(NestedStaticHandleHiding, PublicMemberBehindThePublicStaticHandleIsOk) {
  EXPECT_TRUE(
      ElabOk(NestedStaticHandleClassSrc("int k = 9;", "static Inner m_inst;") +
             NestedStaticHandleModuleSrc("x = Outer::Inner::m_inst.k;")));
}

std::string SiblingStaticHandleClassSrc(const std::string& k_decl,
                                        const std::string& handle_decl,
                                        const std::string& mid_open = "",
                                        const std::string& mid_close = "") {
  return "class Outer;\n  class A;\n    " + k_decl + "\n  endclass\n" +
         mid_open + "  class B;\n    " + handle_decl + "\n  endclass\n" +
         mid_close + "endclass\n";
}

std::string SiblingStaticHandleModuleSrc(const std::string& stmt) {
  return "module m;\n  int x;\n  initial " + stmt + "\nendmodule\n";
}

TEST(SiblingStaticHandleHiding, LocalMemberBehindTheStaticHandleIsReported) {
  ExpectScopedAccessReported(
      SiblingStaticHandleClassSrc("local int k = 9;", "static A a;") +
          SiblingStaticHandleModuleSrc("x = Outer::B::a.k;"),
      "cannot access local member from outside its class");
}

TEST(SiblingStaticHandleHiding,
     LocalMemberBehindTheScopedTypeHandleIsReported) {
  ExpectScopedAccessReported(
      SiblingStaticHandleClassSrc("local int k = 9;", "static Outer::A a;") +
          SiblingStaticHandleModuleSrc("x = Outer::B::a.k;"),
      "cannot access local member from outside its class");
}

TEST(SiblingStaticHandleHiding,
     LocalMemberBehindTheDeeperChainHandleIsReported) {
  ExpectScopedAccessReported(
      SiblingStaticHandleClassSrc("local int k = 9;", "static A a;",
                                  "  class Mid;\n", "  endclass\n") +
          SiblingStaticHandleModuleSrc("x = Outer::Mid::B::a.k;"),
      "cannot access local member from outside its class");
}

TEST(SiblingStaticHandleHiding, PublicMemberBehindThePublicStaticHandleIsOk) {
  EXPECT_TRUE(ElabOk(SiblingStaticHandleClassSrc("int k = 9;", "static A a;") +
                     SiblingStaticHandleModuleSrc("x = Outer::B::a.k;")));
}

TEST(DataHidingElaboration, ASubclassMethodReachesNoBaseLocalMember) {
  ElabFixture f;
  ElaborateSrc(
      "class Base;\n"
      "  local int secret;\n"
      "  protected int guarded;\n"
      "endclass\n"
      "class Derived extends Base;\n"
      "  function int f(); return secret; endfunction\n"
      "  function int g(); return this.secret; endfunction\n"
      "  function int h(); return super.secret; endfunction\n"
      "  function int k(); return guarded + this.guarded; endfunction\n"
      "  function int n(int secret); return secret; endfunction\n"
      "endclass\n"
      "module m; endmodule\n",
      f);
  const char* const kMessage =
      "cannot access local member from outside its class";
  for (const int kLine : {6, 7, 8}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, kLine, "8.18"))
        << kLine;
  }
  for (const int kLine : {9, 10}) {
    EXPECT_FALSE(
        ReportedError(f.diag.Diagnostics(), "cannot access", kLine, "8.18"))
        << kLine;
  }
}

TEST(DataHidingElaboration, HandleAccessFromMethodsAndSubroutinesIsChecked) {
  ElabFixture f;
  ElaborateSrc(
      "class C;\n"
      "  local int secret;\n"
      "  protected int guarded;\n"
      "  function int same(C other); return other.secret; endfunction\n"
      "endclass\n"
      "class D;\n"
      "  C c;\n"
      "  function int f(); return c.secret; endfunction\n"
      "  function int g(); return c.guarded; endfunction\n"
      "endclass\n"
      "module m;\n"
      "  C h;\n"
      "  function int t(); return h.secret; endfunction\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(
      diags, "cannot access local member from outside its class", 8, "8.18"));
  EXPECT_TRUE(ReportedError(diags,
                            "cannot access protected member from outside its "
                            "class hierarchy",
                            9, "8.18"));
  EXPECT_TRUE(ReportedError(
      diags, "cannot access local member from outside its class", 13, "8.18"));
  EXPECT_FALSE(ReportedError(diags, "cannot access", 4, "8.18"));
}

TEST(DataHidingElaboration, ALocalOrProtectedConstructorIsReachedFromInside) {
  ElabFixture f;
  ElaborateSrc(
      "class L;\n"
      "  local function new(); endfunction\n"
      "  static function L make(); L l = new; return l; endfunction\n"
      "endclass\n"
      "class P; protected function new(); endfunction endclass\n"
      "class LD extends L; endclass\n"
      "class PD extends P; endclass\n"
      "module a; class K; endclass K k; initial k = new; endmodule\n"
      "module b; class K; endclass endmodule\n"
      "module m; a ua();\n"
      "  L l = new;\n"
      "  P p;\n"
      "  PD pd;\n"
      "  int da[];\n"
      "  initial begin p = new; pd = new; da = new[2]; end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(diags,
                            "class 'LD' extends 'L', whose constructor is "
                            "local and so is reached by no subclass",
                            6, "8.18"));
  EXPECT_FALSE(ReportedError(diags, "extends 'P'", 7, "8.18"));
  EXPECT_TRUE(ReportedError(
      diags, "cannot access local member from outside its class", 11, "8.18"));
  EXPECT_TRUE(ReportedError(diags,
                            "cannot access protected member from outside its "
                            "class hierarchy",
                            15, "8.18"));
  EXPECT_FALSE(ReportedError(diags, "cannot access", 3, "8.18"));
}

TEST(DataHidingElaboration,
     DISABLED_AccessFromAPackageOrAGenerateBlockIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class C;\n"
      "  local int s;\n"
      "  protected int g;\n"
      "  int pub;\n"
      "endclass\n"
      "package pk;\n"
      "  class K; local int s; protected int g; int pub; endclass\n"
      "  class J;\n"
      "    K k;\n"
      "    function int f(); return k.s; endfunction\n"
      "    function int g2(); return k.g; endfunction\n"
      "    function int h(); return k.pub; endfunction\n"
      "  endclass\n"
      "  function automatic int pf(K h); return h.s; endfunction\n"
      "  function automatic int pg(K h); return h.pub; endfunction\n"
      "  K kk = new;\n"
      "  int y = kk.s;\n"
      "  int z = kk.pub;\n"
      "endpackage\n"
      "module m;\n"
      "  C h; int x;\n"
      "  for (genvar i = 0; i < 1; i++) begin : gl\n"
      "    initial x = h.s;\n"
      "    initial x = h.pub;\n"
      "  end\n"
      "  if (1) begin : gb\n"
      "    always_comb x = h.g;\n"
      "  end\n"
      "  case (1) 1: begin : gc initial x = h.s; end endcase\n"
      "  initial x = pk::pf(pk::kk) + pk::pg(pk::kk) + pk::y + pk::z;\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  for (const int kLine : {10, 14, 17, 23, 29}) {
    EXPECT_TRUE(ReportedError(diags,
                              "cannot access local member from outside its "
                              "class",
                              kLine, "8.18"))
        << kLine;
  }
  for (const int kLine : {11, 27}) {
    EXPECT_TRUE(ReportedError(diags,
                              "cannot access protected member from outside its "
                              "class hierarchy",
                              kLine, "8.18"))
        << kLine;
  }
  for (const int kLine : {12, 15, 18, 24, 30}) {
    EXPECT_FALSE(ReportedError(diags, "cannot access", kLine, "8.18")) << kLine;
  }
}

TEST(DataHidingElaboration, AccessFromEveryOtherPlaceIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class C;\n"
      "  local int s;\n"
      "  protected int g;\n"
      "  int pub;\n"
      "  local function int lf(); return 1; endfunction\n"
      "  local task lt(); endtask\n"
      "  protected task pt(); endtask\n"
      "  function int uses(); return lf() + s; endfunction\n"
      "endclass\n"
      "class D extends C;\n"
      "  function int a(); return lf(); endfunction\n"
      "  task b(); lt(); endtask\n"
      "  task c(); pt(); endtask\n"
      "  task e(); super.lt(); endtask\n"
      "  function int k(); return uses() + pub + g; endfunction\n"
      "endclass\n"
      "function automatic int uf(C h); return h.s; endfunction\n"
      "function automatic int ug(C h); return h.pub; endfunction\n"
      "program pr;\n"
      "  C h; int x;\n"
      "  initial x = h.s;\n"
      "  initial x = h.pub;\n"
      "endprogram\n"
      "interface ifc;\n"
      "  C h; int x;\n"
      "  function automatic int f(); return h.g; endfunction\n"
      "  initial x = h.pub;\n"
      "endinterface\n"
      "checker ck(logic clk);\n"
      "  C h = new;\n"
      "  int x, y;\n"
      "  always_ff @(posedge clk) x <= h.s;\n"
      "  function automatic int cf(); return h.g; endfunction\n"
      "  always_ff @(posedge clk) y <= h.pub;\n"
      "endchecker\n"
      "module m;\n"
      "  C h; D dd; int x; logic clk;\n"
      "  task automatic t(); x = h.s; endtask\n"
      "  final x = h.g;\n"
      "  initial begin\n"
      "    h.pt();\n"
      "    x = dd.g;\n"
      "    x = dd.pub;\n"
      "    dd.lt();\n"
      "  end\n"
      "  pr p(); ifc i(); ck c1(clk);\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  for (const int kLine : {11, 12, 14, 17, 21, 32, 38, 44}) {
    EXPECT_TRUE(ReportedError(diags,
                              "cannot access local member from outside its "
                              "class",
                              kLine, "8.18"))
        << kLine;
  }
  for (const int kLine : {26, 33, 39, 41, 42}) {
    EXPECT_TRUE(ReportedError(diags,
                              "cannot access protected member from outside its "
                              "class hierarchy",
                              kLine, "8.18"))
        << kLine;
  }
  for (const int kLine : {8, 13, 15, 18, 22, 27, 34, 43}) {
    EXPECT_FALSE(ReportedError(diags, "cannot access", kLine, "8.18")) << kLine;
  }
}

}  // namespace
