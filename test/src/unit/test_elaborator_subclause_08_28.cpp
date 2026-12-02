#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(ClassStructElaboration, HandleCastOntoEveryNonClassTypeIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class C; C nx; function C me(); return this; endfunction endclass\n"
      "typedef bit [7:0] byte_t;\n"
      "typedef enum {E0, E1} e_t;\n"
      "typedef struct packed { int a; } s_t;\n"
      "module m;\n"
      "  C h;\n"
      "  C arr [2];\n"
      "  int i;\n"
      "  real r;\n"
      "  string s;\n"
      "  byte_t b;\n"
      "  e_t e;\n"
      "  s_t st;\n"
      "  logic [63:0] w;\n"
      "  initial begin\n"
      "    i = int'(h);\n"
      "    w = longint'(h);\n"
      "    w = logic'(h);\n"
      "    r = real'(h);\n"
      "    s = string'(h);\n"
      "    b = byte_t'(h);\n"
      "    e = e_t'(h);\n"
      "    st = s_t'(h);\n"
      "    w = 64'(h);\n"
      "    w = signed'(h);\n"
      "    w = unsigned'(h);\n"
      "    i = int'(h.nx);\n"
      "    i = int'(arr[0]);\n"
      "    i = int'(h.me());\n"
      "    i = int'(null);\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  for (const int kLine : {16, 17, 18, 19, 20, 21, 22, 23, 25, 26}) {
    EXPECT_TRUE(ReportedError(
        diags, "cannot cast class object handle to a non-class type", kLine,
        "8.4"))
        << kLine;
  }
  EXPECT_TRUE(ReportedError(
      diags, "a size cast works only on an integral value", 24, "6.24.1"));
}

TEST(ClassStructElaboration, HandleCastInEveryScopeIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class C;\n"
      "  int v;\n"
      "  function int g(C o); return int'(o); endfunction\n"
      "endclass\n"
      "function automatic int uf(C o);\n"
      "  return int'(o);\n"
      "endfunction\n"
      "interface ifc;\n"
      "  C h;\n"
      "  int i;\n"
      "  initial i = int'(h);\n"
      "endinterface\n"
      "program prg;\n"
      "  C h;\n"
      "  int i;\n"
      "  initial i = int'(h);\n"
      "endprogram\n"
      "module m;\n"
      "  C h;\n"
      "  int i;\n"
      "  task automatic t(C o);\n"
      "    i = int'(o);\n"
      "  endtask\n"
      "  always_comb i = int'(h);\n"
      "  ifc u ();\n"
      "  prg p ();\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  for (const int kLine : {3, 6, 11, 16, 22, 24}) {
    EXPECT_TRUE(ReportedError(
        diags, "cannot cast class object handle to a non-class type", kLine,
        "8.4"))
        << kLine;
  }
}

struct HandleCastTwins {
  std::string src;
  std::string accepted;
  std::string reported;
};

std::string ClassK() {
  return "class K;\n  function void g(); endfunction\nendclass\n";
}

std::string ModuleCasting(const std::string& decls) {
  return "module m;\n" + decls +
         "  int i;\n  initial begin\n    @\n  end\nendmodule\n";
}

std::string MethodCasting(const std::string& header,
                          const std::string& members) {
  return header + members +
         "  function void m(K o);\n    int i;\n    @\n  endfunction\n"
         "endclass\nmodule top;\nendmodule\n";
}

std::string WithCast(std::string src, const std::string& cast) {
  const std::size_t kAt = src.find('@');
  EXPECT_NE(kAt, std::string::npos) << src;
  if (kAt != std::string::npos) src.replace(kAt, 1, cast);
  return src;
}

void ExpectClassCastAcceptedBesideNonClassCastReported(
    const HandleCastTwins& c) {
  const std::string kAccepted = WithCast(c.src, c.accepted);
  ElabFixture accepted;
  ElaborateSrc(kAccepted, accepted);
  EXPECT_FALSE(accepted.diag.HasErrors()) << kAccepted;
  const std::string kReported = WithCast(c.src, c.reported);
  ElabFixture reported;
  ElaborateSrc(kReported, reported);
  EXPECT_TRUE(
      ReportedError(reported.diag.Diagnostics(),
                    "cannot cast class object handle to a non-class type",
                    LineHolding(kReported, c.reported), "8.4"))
      << kReported;
}

TEST(ClassStructElaboration,
     HandleCastOntoAClassNamedThroughATypedefOrTypeParameterIsAccepted) {
  const std::string kPk = "package pk;\n" + ClassK() +
                          "  typedef K KT;\n  typedef int IT;\nendpackage\n";
  const std::vector<HandleCastTwins> kCases = {
      {ClassK() + ModuleCasting("  typedef K KT;\n  typedef int IT;\n  K h;\n"),
       "KT'(h).g();", "i = IT'(h);"},
      {ClassK() + "typedef K KT;\ntypedef int IT;\n" +
           ModuleCasting("  K h;\n"),
       "KT'(h).g();", "i = IT'(h);"},
      {ClassK() +
           "typedef K KT0;\ntypedef KT0 KT;\ntypedef int IT0;\n"
           "typedef IT0 IT;\n" +
           ModuleCasting("  K h;\n"),
       "KT'(h).g();", "i = IT'(h);"},
      {kPk + ModuleCasting("  import pk::*;\n  K h;\n"), "KT'(h).g();",
       "i = IT'(h);"},
      {kPk + ModuleCasting("  import pk::K;\n  import pk::KT;\n"
                           "  import pk::IT;\n  K h;\n"),
       "KT'(h).g();", "i = IT'(h);"},
      {kPk + ModuleCasting("  import pk::K;\n  typedef pk::KT KT2;\n"
                           "  typedef pk::IT IT2;\n  K h;\n"),
       "KT2'(h).g();", "i = IT2'(h);"},
      {ClassK() + ModuleCasting("  parameter type T = K;\n"
                                "  parameter type U = int;\n  K h;\n"),
       "T'(h).g();", "i = U'(h);"},
      {ClassK() + "module c #(type T = int, type U = K);\n  K h;\n"
                  "  int i;\n  initial begin\n    @\n  end\nendmodule\n"
                  "module m;\n  c #(.T(K), .U(int)) u();\nendmodule\n",
       "T'(h).g();", "i = U'(h);"},
      {ClassK() + "interface ifc;\n  typedef K KT;\n  typedef int IT;\n"
                  "  K h;\n  int i;\n  initial begin\n    @\n  end\n"
                  "endinterface\nmodule m;\n  ifc u();\nendmodule\n",
       "KT'(h).g();", "i = IT'(h);"}};
  for (const HandleCastTwins& c : kCases) {
    ExpectClassCastAcceptedBesideNonClassCastReported(c);
  }
}

TEST(ClassStructElaboration, HandleCastOntoABuiltInClassIsAccepted) {
  const std::vector<HandleCastTwins> kCases = {
      {ModuleCasting("  semaphore h;\n"), "semaphore'(h).put();",
       "i = int'(h);"},
      {ModuleCasting("  mailbox h;\n"), "mailbox'(h).put(i);", "i = int'(h);"},
      {ModuleCasting("  process h;\n"), "process'(h).kill();", "i = int'(h);"},
      {ModuleCasting("  typedef mailbox MB;\n  typedef int IT;\n"
                     "  mailbox h;\n"),
       "MB'(h).put(i);", "i = IT'(h);"}};
  for (const HandleCastTwins& c : kCases) {
    ExpectClassCastAcceptedBesideNonClassCastReported(c);
  }
}

TEST(ClassStructElaboration,
     HandleCastOntoAClassNamedThroughATypedefInASubroutineOrClassIsAccepted) {
  const std::string kTypedefs = "typedef K KT;\ntypedef int IT;\n";
  const std::vector<HandleCastTwins> kCases = {
      {ClassK() + "module m;\n  function void f(K o);\n"
                  "    typedef K KT;\n    typedef int IT;\n"
                  "    let two = 2;\n    int i;\n    @\n"
                  "  endfunction\nendmodule\n",
       "KT'(o).g();", "i = IT'(o);"},
      {ClassK() + "module m;\n  K h;\n  int i;\n  initial begin : b\n"
                  "    typedef K KT;\n    typedef int IT;\n    @\n"
                  "  end\nendmodule\n",
       "KT'(h).g();", "i = IT'(h);"},
      {ClassK() + kTypedefs +
           "function automatic void uf(K o);\n  int i;\n  @\nendfunction\n"
           "module top;\nendmodule\n",
       "KT'(o).g();", "i = IT'(o);"},
      {ClassK() +
           MethodCasting("class C;\n", "  typedef K KT;\n  typedef int IT;\n"),
       "KT'(o).g();", "i = IT'(o);"},
      {ClassK() +
           "class B;\n  typedef K KT;\n  typedef int IT;\n"
           "endclass\n" +
           MethodCasting("class C extends B;\n", ""),
       "KT'(o).g();", "i = IT'(o);"},
      {ClassK() + kTypedefs + MethodCasting("class C;\n", ""), "KT'(o).g();",
       "i = IT'(o);"},
      {ClassK() + MethodCasting(
                      "class C #(int W = 1, type T = K, type U = int);\n", ""),
       "T'(o).g();", "i = U'(o);"}};
  for (const HandleCastTwins& c : kCases) {
    ExpectClassCastAcceptedBesideNonClassCastReported(c);
  }
}

TEST(ClassStructElaboration,
     HandleAssignmentAndDynamicCastBetweenClassesAreAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "class D; int a; endclass\n"
      "class E extends D; endclass\n"
      "module m;\n"
      "  D d, d2;\n"
      "  E e;\n"
      "  int i;\n"
      "  initial begin\n"
      "    e = new;\n"
      "    d = e;\n"
      "    d2 = d;\n"
      "    i = $cast(e, d);\n"
      "    i = (d == null);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassStructElaboration,
     DISABLED_CastOfThisAMemberAnElementOrAResultIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class C;\n"
      "  C nx;\n"
      "  function int f(); return int'(this); endfunction\n"
      "  function C me(); return this; endfunction\n"
      "endclass\n"
      "package pk;\n"
      "  class P; endclass\n"
      "  function automatic int pf(P o);\n"
      "    return int'(o);\n"
      "  endfunction\n"
      "endpackage\n"
      "module m;\n"
      "  C h;\n"
      "  C arr [2];\n"
      "  int i;\n"
      "  initial begin\n"
      "    h = new;\n"
      "    i = int'(h.nx);\n"
      "    i = int'(arr[0]);\n"
      "    i = int'(h.me());\n"
      "  end\n"
      "  if (1) begin : g\n"
      "    C gh;\n"
      "    int gi;\n"
      "    initial gi = int'(gh);\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  for (const int kLine : {3, 9, 18, 19, 20, 25}) {
    EXPECT_TRUE(ReportedError(
        diags, "cannot cast class object handle to a non-class type", kLine,
        "8.4"))
        << kLine;
  }
}

}  // namespace
