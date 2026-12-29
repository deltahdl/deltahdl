#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

struct Bar {
  std::string_view message;
  std::string_view subclause;
};

constexpr Bar kInATask{
    .message = "automatic task variable in nonblocking assignment",
    .subclause = "13.3.2"};
constexpr Bar kInAFunction{
    .message = "automatic variable in nonblocking assignment",
    .subclause = "10.4.2"};
constexpr Bar kInAProcedure{
    .message = "automatic variable in nonblocking assignment",
    .subclause = "6.21"};

struct Barred {
  uint32_t line;
  const Bar& bar;
};

void ExpectOnly(std::initializer_list<Barred> barred, const std::string& src) {
  ElabFixture f;
  ElaborateSrc(src, f);
  for (const Barred& at : barred) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), at.bar.message, at.line,
                              at.bar.subclause));
  }
  EXPECT_EQ(f.diag.ErrorCount(), barred.size())
      << ErrorsOf(f.diag.Diagnostics());
}

TEST(NonblockingThroughAHandle, ATypeNamedInTheClassElaborates) {
  ExpectOnly({},
             "interface ifc; logic sig; endinterface\n"
             "class E; int v; endclass\n"
             "class B; typedef E BH; endclass\n"
             "class C extends B;\n"
             "  typedef E H;\n"
             "  typedef virtual ifc VI;\n"
             "  class N; int v; endclass\n"
             "  task t();\n"
             "    H a;\n"
             "    N b;\n"
             "    BH c;\n"
             "    VI d;\n"
             "    C::H e;\n"
             "    C::N f;\n"
             "    H g[2];\n"
             "    a.v <= 1;\n"
             "    b.v <= 1;\n"
             "    c.v <= 1;\n"
             "    d.sig <= 1;\n"
             "    e.v <= 1;\n"
             "    f.v <= 1;\n"
             "    g[0].v <= 1;\n"
             "  endtask\n"
             "  function void u();\n"
             "    H a;\n"
             "    N b;\n"
             "    BH c;\n"
             "    VI d;\n"
             "    a.v <= 1;\n"
             "    b.v <= 1;\n"
             "    c.v <= 1;\n"
             "    d.sig <= 1;\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "  C c;\n"
             "endmodule\n");
}

TEST(NonblockingThroughAHandle, ATypedefOfTheBodyNamesTheTypeWhereItIsVisible) {
  ExpectOnly({{.line = 23, .bar = kInATask}, {.line = 33, .bar = kInATask}},
             "class E; int v; endclass\n"
             "module m;\n"
             "  typedef struct { int v; } S;\n"
             "  task automatic t();\n"
             "    typedef E H;\n"
             "    H a;\n"
             "    a.v <= 1;\n"
             "  endtask\n"
             "  function automatic void f();\n"
             "    typedef E H;\n"
             "    H a;\n"
             "    a.v <= 1;\n"
             "  endfunction\n"
             "  task automatic two();\n"
             "    begin\n"
             "      typedef E H;\n"
             "      H a;\n"
             "      a.v <= 1;\n"
             "    end\n"
             "    begin\n"
             "      typedef S H;\n"
             "      H a;\n"
             "      a.v <= 1;\n"
             "    end\n"
             "  endtask\n"
             "  task automatic hidden();\n"
             "    typedef S H;\n"
             "    H a;\n"
             "    begin\n"
             "      typedef E H;\n"
             "      H b;\n"
             "      b.v <= 1;\n"
             "      a.v <= 1;\n"
             "    end\n"
             "  endtask\n"
             "  initial begin\n"
             "    typedef E H;\n"
             "    automatic H a;\n"
             "    a = new;\n"
             "    a.v <= 1;\n"
             "  end\n"
             "endmodule\n");
}

TEST(NonblockingThroughAHandle, AStructureHoldingTheHandleIsNotWritten) {
  ExpectOnly({{.line = 16, .bar = kInATask},
              {.line = 17, .bar = kInATask},
              {.line = 18, .bar = kInATask},
              {.line = 19, .bar = kInATask},
              {.line = 20, .bar = kInATask},
              {.line = 28, .bar = kInAProcedure}},
             "interface ifc; logic sig; endinterface\n"
             "class E; int v; int a[2]; endclass\n"
             "module m;\n"
             "  typedef struct { E h; virtual ifc vi; int n; } S;\n"
             "  typedef struct { S s; E hs[2]; } W;\n"
             "  task automatic t();\n"
             "    S s;\n"
             "    W w;\n"
             "    S ss[2];\n"
             "    s.h.v <= 1;\n"
             "    s.vi.sig <= 1;\n"
             "    w.s.h.v <= 1;\n"
             "    w.hs[1].v <= 1;\n"
             "    ss[1].h.v <= 1;\n"
             "    ss[1].h.a[0] <= 1;\n"
             "    s.n <= 1;\n"
             "    w.s.n <= 1;\n"
             "    ss[1].n <= 1;\n"
             "    s.h <= null;\n"
             "    w.hs[0] <= null;\n"
             "  endtask\n"
             "  initial begin\n"
             "    automatic S s;\n"
             "    automatic E e;\n"
             "    e = new;\n"
             "    s.h = e;\n"
             "    s.h.v <= 1;\n"
             "    s.n <= 1;\n"
             "  end\n"
             "endmodule\n");
}

TEST(NonblockingThroughAHandle, AMemberOfAUnionIsPartOfTheVariable) {
  ExpectOnly({{.line = 10, .bar = kInATask}, {.line = 11, .bar = kInATask}},
             "module m;\n"
             "  typedef union { int n; byte b; } U;\n"
             "  typedef struct { U u; } S;\n"
             "  class E; U u; endclass\n"
             "  task automatic t();\n"
             "    U u;\n"
             "    S s;\n"
             "    E e;\n"
             "    static U k;\n"
             "    u.n <= 1;\n"
             "    s.u.b <= 1;\n"
             "    k.n <= 1;\n"
             "    e.u.n <= 1;\n"
             "  endtask\n"
             "endmodule\n");
}

TEST(NonblockingThroughAHandle, ATypeParameterGivenAClassElaborates) {
  ExpectOnly({},
             "class E; int v; endclass\n"
             "class F extends E; endclass\n"
             "typedef struct { E h; } P;\n"
             "class G #(type T = E);\n"
             "  typedef T U;\n"
             "  function void f();\n"
             "    T a;\n"
             "    U b;\n"
             "    a.v <= 1;\n"
             "    b.v <= 1;\n"
             "  endfunction\n"
             "  task t();\n"
             "    T a;\n"
             "    a.v <= 1;\n"
             "  endtask\n"
             "endclass\n"
             "class Q #(type T = P);\n"
             "  task t();\n"
             "    T a;\n"
             "    a.h.v <= 1;\n"
             "  endtask\n"
             "endclass\n"
             "module m;\n"
             "  G g;\n"
             "  G #(F) h;\n"
             "  Q q;\n"
             "endmodule\n");
}

TEST(NonblockingThroughAHandle, ATypeParameterGivenAStructureIsReported) {
  ExpectOnly({{.line = 9, .bar = kInAFunction},
              {.line = 10, .bar = kInAFunction},
              {.line = 14, .bar = kInATask},
              {.line = 21, .bar = kInATask},
              {.line = 25, .bar = kInATask},
              {.line = 31, .bar = kInATask}},
             "class E; int v; endclass\n"
             "typedef struct { int v; } S;\n"
             "typedef struct { E h; int n; } P;\n"
             "class G #(type T = E);\n"
             "  typedef T U;\n"
             "  function void f();\n"
             "    T a;\n"
             "    U b;\n"
             "    a.v <= 1;\n"
             "    b.v <= 1;\n"
             "  endfunction\n"
             "  task t();\n"
             "    T a;\n"
             "    a.v <= 1;\n"
             "  endtask\n"
             "endclass\n"
             "class Q #(type T = P);\n"
             "  task t();\n"
             "    T a;\n"
             "    a.h.v <= 1;\n"
             "    a.n <= 1;\n"
             "  endtask\n"
             "  task u();\n"
             "    T a, b;\n"
             "    a <= b;\n"
             "  endtask\n"
             "endclass\n"
             "module n #(type T = E);\n"
             "  task automatic t();\n"
             "    T a;\n"
             "    a.v <= 1;\n"
             "  endtask\n"
             "endmodule\n"
             "module m;\n"
             "  G #(E) g;\n"
             "  G #(S) h;\n"
             "  Q q;\n"
             "  n #(E) u();\n"
             "  n #(S) w();\n"
             "endmodule\n");
}

TEST(NonblockingInEveryBody, AMethodWrittenOutsideItsClassIsJudged) {
  ExpectOnly({{.line = 8, .bar = kInAFunction},
              {.line = 14, .bar = kInATask},
              {.line = 25, .bar = kInAFunction},
              {.line = 31, .bar = kInATask},
              {.line = 42, .bar = kInAFunction},
              {.line = 47, .bar = kInATask}},
             "class C;\n"
             "  extern function void f();\n"
             "  extern task t();\n"
             "endclass\n"
             "function void C::f();\n"
             "  int x;\n"
             "  static int s;\n"
             "  x <= 1;\n"
             "  s <= 1;\n"
             "endfunction\n"
             "task C::t();\n"
             "  int y;\n"
             "  static int s;\n"
             "  y <= 1;\n"
             "  s <= 1;\n"
             "endtask\n"
             "package q;\n"
             "  class D;\n"
             "    extern function void f();\n"
             "    extern task t();\n"
             "  endclass\n"
             "  function void D::f();\n"
             "    int x;\n"
             "    static int s;\n"
             "    x <= 1;\n"
             "    s <= 1;\n"
             "  endfunction\n"
             "  task D::t();\n"
             "    int y;\n"
             "    static int s;\n"
             "    y <= 1;\n"
             "    s <= 1;\n"
             "  endtask\n"
             "endpackage\n"
             "module m;\n"
             "  class E;\n"
             "    extern function void f(int a);\n"
             "    extern task t(int b);\n"
             "  endclass\n"
             "  function void E::f(int a);\n"
             "    static int s;\n"
             "    a <= 1;\n"
             "    s <= 1;\n"
             "  endfunction\n"
             "  task E::t(int b);\n"
             "    static int s;\n"
             "    b <= 1;\n"
             "    s <= 1;\n"
             "  endtask\n"
             "endmodule\n");
}

TEST(NonblockingInEveryBody, ASubroutineOutsideEveryModuleIsJudged) {
  ExpectOnly({{.line = 6, .bar = kInAFunction},
              {.line = 12, .bar = kInATask},
              {.line = 19, .bar = kInAFunction},
              {.line = 25, .bar = kInATask},
              {.line = 32, .bar = kInAFunction},
              {.line = 38, .bar = kInATask},
              {.line = 44, .bar = kInAFunction}},
             "package q;\n"
             "  class C;\n"
             "    function void f();\n"
             "      int x;\n"
             "      static int s;\n"
             "      x <= 1;\n"
             "      s <= 1;\n"
             "    endfunction\n"
             "    task t();\n"
             "      int y;\n"
             "      static int s;\n"
             "      y <= 1;\n"
             "      s <= 1;\n"
             "    endtask\n"
             "  endclass\n"
             "  function automatic void f();\n"
             "    int x;\n"
             "    static int s;\n"
             "    x <= 1;\n"
             "    s <= 1;\n"
             "  endfunction\n"
             "  task automatic t();\n"
             "    int y;\n"
             "    static int s;\n"
             "    y <= 1;\n"
             "    s <= 1;\n"
             "  endtask\n"
             "endpackage\n"
             "function automatic void f();\n"
             "  int x;\n"
             "  static int s;\n"
             "  x <= 1;\n"
             "  s <= 1;\n"
             "endfunction\n"
             "task automatic t();\n"
             "  int y;\n"
             "  static int s;\n"
             "  y <= 1;\n"
             "  s <= 1;\n"
             "endtask\n"
             "package automatic r;\n"
             "  function void f();\n"
             "    int x;\n"
             "    x <= 1;\n"
             "  endfunction\n"
             "endpackage\n"
             "package u;\n"
             "  function void f();\n"
             "    int x;\n"
             "    x <= 1;\n"
             "  endfunction\n"
             "  task t(int a);\n"
             "    a <= 1;\n"
             "  endtask\n"
             "endpackage\n"
             "module m;\n"
             "endmodule\n");
}

TEST(NonblockingInEveryBody, AMethodOfANestedClassIsJudged) {
  ExpectOnly({{.line = 6, .bar = kInAFunction},
              {.line = 12, .bar = kInATask},
              {.line = 23, .bar = kInATask}},
             "class C;\n"
             "  class N;\n"
             "    function void f();\n"
             "      int x;\n"
             "      static int s;\n"
             "      x <= 1;\n"
             "      s <= 1;\n"
             "    endfunction\n"
             "    task t();\n"
             "      int y;\n"
             "      static int s;\n"
             "      y <= 1;\n"
             "      s <= 1;\n"
             "    endtask\n"
             "  endclass\n"
             "endclass\n"
             "module m;\n"
             "  class D;\n"
             "    class N;\n"
             "      task t();\n"
             "        int y;\n"
             "        static int s;\n"
             "        y <= 1;\n"
             "        s <= 1;\n"
             "      endtask\n"
             "    endclass\n"
             "  endclass\n"
             "endmodule\n");
}

TEST(NonblockingInEveryBody, TheVariableNamedLikeAnAutomaticFunctionIsJudged) {
  ExpectOnly({{.line = 3, .bar = kInAFunction},
              {.line = 10, .bar = kInAFunction},
              {.line = 16, .bar = kInAFunction},
              {.line = 20, .bar = kInAFunction}},
             "package q;\n"
             "  function automatic int f();\n"
             "    f <= 1;\n"
             "  endfunction\n"
             "  function int g();\n"
             "    g <= 1;\n"
             "  endfunction\n"
             "  class C;\n"
             "    function int h();\n"
             "      h <= 1;\n"
             "    endfunction\n"
             "  endclass\n"
             "endpackage\n"
             "module m;\n"
             "  function automatic int f();\n"
             "    f <= 1;\n"
             "  endfunction\n"
             "  function automatic logic [3:0] p();\n"
             "    p = 0;\n"
             "    p[1:0] <= 1;\n"
             "  endfunction\n"
             "  function int g();\n"
             "    g <= 1;\n"
             "  endfunction\n"
             "endmodule\n");
}

TEST(NonblockingInEveryBody, AProcedureOfAnAutomaticElementIsJudged) {
  ExpectOnly({{.line = 5, .bar = kInAProcedure},
              {.line = 10, .bar = kInAProcedure},
              {.line = 18, .bar = kInAProcedure},
              {.line = 26, .bar = kInAProcedure},
              {.line = 35, .bar = kInAProcedure}},
             "module automatic a;\n"
             "  initial begin\n"
             "    int x;\n"
             "    static int s;\n"
             "    x <= 1;\n"
             "    s <= 1;\n"
             "  end\n"
             "  always begin : named\n"
             "    int x;\n"
             "    x <= 1;\n"
             "    #10;\n"
             "  end\n"
             "endmodule\n"
             "program automatic p;\n"
             "  initial begin\n"
             "    int x;\n"
             "    static int s;\n"
             "    x <= 1;\n"
             "    s <= 1;\n"
             "  end\n"
             "endprogram\n"
             "interface automatic i;\n"
             "  initial begin\n"
             "    int x;\n"
             "    static int s;\n"
             "    x <= 1;\n"
             "    s <= 1;\n"
             "  end\n"
             "endinterface\n"
             "module automatic g;\n"
             "  if (1) begin\n"
             "    initial begin\n"
             "      begin\n"
             "        int x;\n"
             "        x <= 1;\n"
             "      end\n"
             "    end\n"
             "  end\n"
             "endmodule\n"
             "module m;\n"
             "  initial begin\n"
             "    int x;\n"
             "    x <= 1;\n"
             "  end\n"
             "  a a1();\n"
             "  p p1();\n"
             "  i i1();\n"
             "  g g1();\n"
             "endmodule\n");
}

TEST(NonblockingInEveryBody, AReferenceIsWrittenOnlyWhenItIsStatic) {
  ExpectOnly({{.line = 4, .bar = kInAFunction},
              {.line = 9, .bar = kInATask},
              {.line = 23, .bar = kInAFunction},
              {.line = 28, .bar = kInATask},
              {.line = 32, .bar = kInAFunction}},
             "package p;\n"
             "  function automatic void f(ref static int r, ref int s);\n"
             "    r <= 1;\n"
             "    s <= 1;\n"
             "  endfunction\n"
             "  class D;\n"
             "    task t(ref static int r, ref int s);\n"
             "      r <= 1;\n"
             "      s <= 1;\n"
             "    endtask\n"
             "  endclass\n"
             "endpackage\n"
             "class C;\n"
             "  extern function void f(ref static int r, ref int s);\n"
             "endclass\n"
             "typedef struct { int v; } S;\n"
             "function void C::f(ref static int r, ref int s);\n"
             "  r <= 1;\n"
             "  begin\n"
             "    static int k;\n"
             "    k <= 1;\n"
             "  end\n"
             "  s <= 1;\n"
             "endfunction\n"
             "module m;\n"
             "  task automatic t(ref static S r, ref S s);\n"
             "    r.v <= 1;\n"
             "    s.v <= 1;\n"
             "  endtask\n"
             "  function automatic void f(ref static int r, ref int s);\n"
             "    r <= 1;\n"
             "    s <= 1;\n"
             "  endfunction\n"
             "endmodule\n");
}

TEST(NonblockingInEveryBody, ACodeBlockHasVariablesOfItsOwn) {
  ExpectOnly({{.line = 7, .bar = kInATask},
              {.line = 10, .bar = kInATask},
              {.line = 11, .bar = kInATask},
              {.line = 15, .bar = kInATask}},
             "module m;\n"
             "  int x;\n"
             "  task automatic t();\n"
             "    int y;\n"
             "    randsequence (main)\n"
             "      main : first second third := 1 { static int y; y <= 1; };\n"
             "      first : { automatic int x; x <= 1; }\n"
             "              { x <= 1; };\n"
             "      second : { static int y; y <= 1; }\n"
             "               { y <= 1; };\n"
             "      third : first := 1 { automatic int x; x <= 1; };\n"
             "    endsequence\n"
             "    x <= 1;\n"
             "    begin\n"
             "      y <= 1;\n"
             "    end\n"
             "  endtask\n"
             "endmodule\n");
}

TEST(NonblockingInEveryBody, ABodyReachedTwiceIsReportedOnce) {
  ExpectOnly({{.line = 5, .bar = kInAFunction},
              {.line = 11, .bar = kInATask},
              {.line = 19, .bar = kInATask}},
             "class C #(type T = int);\n"
             "  function void f();\n"
             "    T x;\n"
             "    static T s;\n"
             "    x <= 1;\n"
             "    s <= 1;\n"
             "  endfunction\n"
             "  task t();\n"
             "    T y;\n"
             "    static T s;\n"
             "    y <= 1;\n"
             "    s <= 1;\n"
             "  endtask\n"
             "endclass\n"
             "module n #(type T = int);\n"
             "  task automatic t();\n"
             "    T a;\n"
             "    static T s;\n"
             "    a <= 1;\n"
             "    s <= 1;\n"
             "  endtask\n"
             "endmodule\n"
             "module m;\n"
             "  C #(int) c;\n"
             "  C #(byte) d;\n"
             "  n #(int) u();\n"
             "  n #(byte) w();\n"
             "endmodule\n");
}

}  // namespace
