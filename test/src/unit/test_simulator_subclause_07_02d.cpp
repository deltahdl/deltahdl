#include <gtest/gtest.h>

#include <format>
#include <span>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

std::string RunClean(const std::string& src) {
  SimFixture f;
  std::string out = RunCapture(src, f);
  EXPECT_FALSE(f.has_errors) << src;
  return out;
}

constexpr std::string_view kEachKind =
    "  bit [1:0] v;\n"
    "  covergroup cg; coverpoint v { bins b[] = {[0:3]}; } endgroup\n"
    "  typedef struct { int n; semaphore sem; mailbox mb;\n"
    "                   weak_reference #(P) w; cg g; } S;\n";

std::string UseOfEachKind(std::string_view held) {
  return std::format(
      "    p = new; p.v = 6; {0}.n = 3;\n"
      "    {0}.sem = new(2); {0}.mb = new; {0}.w = new(p); {0}.g = new;\n"
      "    {0}.mb.put(7); {0}.mb.get(got);\n"
      "    a = {0}.sem.try_get(2); b = {0}.sem.try_get(1);\n"
      "    $write(\"%0d %0d %0d \", a, b, got);\n"
      "    q = {0}.w.get(); v = 1; {0}.g.sample();\n"
      "    void'({0}.g.get_inst_coverage(a, tot));\n"
      "    $write(\"%0d %0d %0d \", q.v, a, tot);\n"
      "    {0}.w.clear(); q = {0}.w.get();\n"
      "    $display(\"%0d %0d\", q == null, {0}.n);\n",
      held);
}

void ExpectEachKindHeldIn(std::string_view held, std::string_view declared,
                          std::string_view built) {
  EXPECT_EQ(RunClean(std::format(
                "class P; int v; endclass\nmodule t;\n{}{}"
                "  P p, q; int a, b, got, tot;\n  initial begin\n{}{}"
                "  end\nendmodule\n",
                kEachKind, declared, built, UseOfEachKind(held))),
            "1 0 7 6 1 4 1 3\n")
      << held;
}

TEST(StructBuiltInMember, ASemaphoreMemberHoldsTheKeysNewGivesIt) {
  EXPECT_EQ(RunClean("module t;\n"
                     "  typedef struct { int n; semaphore sem; } S;\n"
                     "  S s; int a, b, c, d, e;\n"
                     "  initial begin\n"
                     "    s.n = 5; s.sem = new(2);\n"
                     "    a = s.sem.try_get(2); b = s.sem.try_get(1);\n"
                     "    s.sem.put(3); s.sem.get(2);\n"
                     "    c = s.sem.try_get(1); d = s.sem.try_get(1);\n"
                     "    s.sem = new; e = s.sem.try_get(1);\n"
                     "    $display(\"%0d %0d %0d %0d %0d %0d\", a, b, c, d, "
                     "e, s.n);\n"
                     "  end\n"
                     "endmodule\n"),
            "1 0 1 0 0 5\n");
}

TEST(StructBuiltInMember, AGetOnASemaphoreMemberWaitsForItsKeys) {
  EXPECT_EQ(RunClean("module t;\n"
                     "  struct { semaphore sem; int n; } s;\n"
                     "  initial begin\n"
                     "    s.sem = new;\n"
                     "    fork\n"
                     "      begin s.sem.get(2); $display(\"%0d\", $time); end\n"
                     "      begin #3 s.sem.put(1); #4 s.sem.put(1); end\n"
                     "    join\n"
                     "  end\n"
                     "endmodule\n"),
            "7\n");
}

TEST(StructBuiltInMember, AMailboxMemberIsBuiltWithAndWithoutABound) {
  EXPECT_EQ(
      RunClean("module t;\n"
               "  typedef struct { mailbox mb; mailbox #(int) b; } S;\n"
               "  S s; int v, w, p, r, k, m, n;\n"
               "  initial begin\n"
               "    s.mb = new; s.b = new(1);\n"
               "    s.mb.put(7); s.mb.put(8); s.mb.put(9); s.b.put(4);\n"
               "    r = s.b.try_put(5); m = s.mb.num(); n = s.b.num();\n"
               "    s.mb.peek(p); s.mb.get(v); k = s.mb.try_get(w);\n"
               "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", r, m, n, p, v,\n"
               "             k, w);\n"
               "    s.b.get(v); r = s.b.try_get(w); n = s.mb.num();\n"
               "    $display(\"%0d %0d %0d\", v, r, n);\n"
               "  end\n"
               "endmodule\n"),
      "0 3 1 7 7 1 8\n4 0 1\n");
}

TEST(StructBuiltInMember, AGetOnAMailboxMemberWaitsForAMessage) {
  EXPECT_EQ(RunClean("module t;\n"
                     "  struct { mailbox mb; int n; } s;\n"
                     "  int v;\n"
                     "  initial begin\n"
                     "    s.mb = new(1);\n"
                     "    fork\n"
                     "      begin s.mb.get(v); $write(\"%0d %0d \", v, "
                     "$time); end\n"
                     "      #4 s.mb.put(6);\n"
                     "    join\n"
                     "    s.mb.put(1);\n"
                     "    fork\n"
                     "      begin s.mb.put(2); $display(\"%0d\", $time); end\n"
                     "      #5 s.mb.get(v);\n"
                     "    join\n"
                     "  end\n"
                     "endmodule\n"),
            "6 4 9\n");
}

TEST(StructBuiltInMember, AWeakReferenceMemberGivesItsReferentUntilCleared) {
  EXPECT_EQ(RunClean("class P; int v; endclass\n"
                     "module t;\n"
                     "  typedef struct { int n; weak_reference #(P) w; } S;\n"
                     "  S s; P p, q, r;\n"
                     "  initial begin\n"
                     "    p = new; p.v = 6; s.n = 2; s.w = new(p);\n"
                     "    q = s.w.get(); s.w.clear(); r = s.w.get();\n"
                     "    $display(\"%0d %0d %0d %0d\", q == p, q.v, "
                     "r == null, s.n);\n"
                     "  end\n"
                     "endmodule\n"),
            "1 6 1 2\n");
}

TEST(StructBuiltInMember, ACovergroupMemberSamplesAnInstanceOfItsOwn) {
  EXPECT_EQ(
      RunClean("module t;\n"
               "  bit [1:0] v; int a, b, c, m, n;\n"
               "  covergroup cg; coverpoint v { bins b[] = {[0:3]}; } "
               "endgroup\n"
               "  covergroup ca(int hi);\n"
               "    coverpoint v { bins b[] = {[0:hi]}; } endgroup\n"
               "  typedef struct { int n; cg g; ca h; } S;\n"
               "  S s, u;\n"
               "  initial begin\n"
               "    s.n = 9; s.g = new; u.g = new; s.h = new(1);\n"
               "    v = 1; s.g.sample(); s.h.sample();\n"
               "    v = 2; s.g.sample(); u.g.sample();\n"
               "    void'(s.g.get_inst_coverage(a, m));\n"
               "    void'(u.g.get_inst_coverage(b, m));\n"
               "    void'(s.h.get_inst_coverage(c, n));\n"
               "    $display(\"%0d %0d %0d %0d %0d %0.2f %0d\", a, b, m, c, "
               "n,\n"
               "             s.g.get_inst_coverage(), s.n);\n"
               "  end\n"
               "endmodule\n"),
      "2 1 4 1 2 50.00 9\n");
}

TEST(StructBuiltInMember, ACovergroupOfEachScopeIsBuiltInAMember) {
  EXPECT_EQ(
      RunClean("bit [1:0] uv;\n"
               "covergroup ucg; coverpoint uv { bins x = {1}; } endgroup\n"
               "typedef struct { int n; ucg g; } US;\n"
               "package p;\n"
               "  bit [1:0] pv;\n"
               "  covergroup pcg; coverpoint pv { bins x = {1}; bins y = {2};\n"
               "    } endgroup\n"
               "  typedef struct { int n; pcg g; } PS;\n"
               "endpackage\n"
               "module t;\n"
               "  import p::*;\n"
               "  typedef struct { int n; pcg g; p::pcg h; } IS;\n"
               "  US us; PS ps; IS im; int a, b, c, d, m, n, k, l;\n"
               "  initial begin\n"
               "    us.g = new; ps.g = new; im.g = new; im.h = new;\n"
               "    uv = 1; pv = 1; us.g.sample(); ps.g.sample();\n"
               "    im.g.sample(); pv = 2; im.g.sample();\n"
               "    void'(us.g.get_inst_coverage(a, m));\n"
               "    void'(ps.g.get_inst_coverage(b, n));\n"
               "    void'(im.g.get_inst_coverage(c, k));\n"
               "    void'(im.h.get_inst_coverage(d, l));\n"
               "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", a, m, b, n,\n"
               "             c, k, d, l);\n"
               "  end\n"
               "endmodule\n"),
      "1 1 1 2 2 2 0 2\n");
}

TEST(StructBuiltInMember, AStructureImportedAloneHoldsItsPackagesObjects) {
  EXPECT_EQ(
      RunClean("package p;\n"
               "  class PC; int v = 3; endclass\n"
               "  bit [1:0] pv;\n"
               "  covergroup pcg; coverpoint pv { bins x = {1}; bins y = {2};\n"
               "    } endgroup\n"
               "  typedef struct { int n; PC h; pcg g; } PS;\n"
               "  typedef struct { int k; PS in; } PO;\n"
               "endpackage\n"
               "module t;\n"
               "  import p::PS;\n"
               "  import p::PO;\n"
               "  PS s; PO o; p::PC c, d; int a, b, m, n;\n"
               "  initial begin\n"
               "    s.n = 8; s.h = new; s.g = new; o.in.h = new;\n"
               "    o.in.g = new; o.k = 9; c = s.h; d = o.in.h; d.v = 4;\n"
               "    p::pv = 1; s.g.sample(); p::pv = 2; s.g.sample();\n"
               "    o.in.g.sample();\n"
               "    void'(s.g.get_inst_coverage(a, m));\n"
               "    void'(o.in.g.get_inst_coverage(b, n));\n"
               "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", c.v, d.v, a, "
               "m,\n"
               "             b, n, s.n, o.k);\n"
               "  end\n"
               "endmodule\n"),
      "3 4 2 2 1 2 8 9\n");
}

TEST(StructBuiltInMember, EachKindIsBuiltWhereverTheStructureIsHeld) {
  ExpectEachKindHeldIn("s", "  S s;\n", "");
  ExpectEachKindHeldIn("o.in", "  typedef struct { int k; S in; } O;\n  O o;\n",
                       "");
  ExpectEachKindHeldIn("arr[1]", "  S arr[2];\n", "");
  ExpectEachKindHeldIn("k.s", "  class K; S s; endclass\n  K k;\n",
                       "    k = new;\n");
}

TEST(StructBuiltInMember, EachKindIsBuiltFromInsideAMethodOfTheStructsObject) {
  EXPECT_EQ(RunClean(std::format(
                "class P; int v; endclass\nmodule t;\n{}"
                "  class K;\n    S s; int a, b, got, tot; P p, q;\n"
                "    task run();\n{}    endtask\n  endclass\n"
                "  K k;\n  initial begin k = new; k.run(); end\nendmodule\n",
                kEachKind, UseOfEachKind("s"))),
            "1 0 7 6 1 4 1 3\n");
}

TEST(StructBuiltInMember, StructuresOfOneTypeHoldObjectsOfTheirOwn) {
  EXPECT_EQ(
      RunClean("class P; int v; endclass\n"
               "module t;\n"
               "  typedef struct { semaphore sem; mailbox mb;\n"
               "                   weak_reference #(P) w; } S;\n"
               "  S s, u; P p, q, x, y; int a, b, c, d;\n"
               "  initial begin\n"
               "    p = new; p.v = 1; q = new; q.v = 2;\n"
               "    s.sem = new(1); u.sem = new(3); s.mb = new; u.mb = new;\n"
               "    s.w = new(p); u.w = new(q);\n"
               "    a = s.sem.try_get(2); b = u.sem.try_get(2);\n"
               "    s.mb.put(4); c = s.mb.num(); d = u.mb.num();\n"
               "    s.w.clear(); x = s.w.get(); y = u.w.get();\n"
               "    $display(\"%0d %0d %0d %0d %0d %0d\", a, b, c, d,\n"
               "             x == null, y.v);\n"
               "  end\n"
               "endmodule\n"),
      "0 1 1 0 1 2\n");
}

TEST(StructBuiltInMember, EachKindIsBuiltInAStructureDeclaredInABlock) {
  EXPECT_EQ(
      RunClean("class P; int v; endclass\n"
               "module t;\n"
               "  typedef semaphore sem_t;\n"
               "  bit [1:0] v;\n"
               "  covergroup cg; coverpoint v { bins b[] = {[0:3]}; } "
               "endgroup\n"
               "  task automatic run();\n"
               "    struct { int n; semaphore sem; std::mailbox mb;\n"
               "             std::weak_reference #(P) w; cg g; sem_t t; } l;\n"
               "    P p, q; int a, b, c, d, m;\n"
               "    p = new; p.v = 6; l.n = 3;\n"
               "    l.sem = new(2); l.mb = new; l.w = new(p); l.g = new;\n"
               "    l.t = new(1); l.mb.put(7); l.mb.get(a);\n"
               "    b = l.sem.try_get(2); c = l.t.try_get(2);\n"
               "    q = l.w.get(); v = 1; l.g.sample();\n"
               "    void'(l.g.get_inst_coverage(d, m));\n"
               "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", a, b, c, q.v, "
               "d, m,\n"
               "             l.n);\n"
               "  endtask\n"
               "  initial run();\n"
               "endmodule\n"),
      "7 1 0 6 1 4 3\n");
}

TEST(StructBuiltInMember, AClassNamedLikeAnOuterLetIsTheMembersType) {
  EXPECT_EQ(RunClean("let C = 5;\n"
                     "module t;\n"
                     "  class C; int v = 7; endclass\n"
                     "  task automatic run();\n"
                     "    struct { int n; C h; } s;\n"
                     "    C o;\n"
                     "    s.n = 3; s.h = new; o = s.h; o.v++;\n"
                     "    $display(\"%0d %0d\", s.n, s.h.v);\n"
                     "  endtask\n"
                     "  initial run();\n"
                     "endmodule\n"),
            "3 8\n");
}

constexpr std::string_view kStructuresBesideAnObject =
    "module t;\n"
    "  typedef struct { int f[3]; int x; longint id; } s_t;\n"
    "  typedef struct { int pad; s_t in; } w_t;\n"
    "  class C; int f[3]; int x; endclass\n"
    "  class H; s_t s; endclass\n"
    "  s_t s, sa[2];\n"
    "  w_t w;\n"
    "  H h;\n"
    "  C c;\n"
    "  int r[3];\n"
    "  int bad;\n";

std::string RunBesideAnObject(std::string_view rest) {
  return RunClean(std::string(kStructuresBesideAnObject) + std::string(rest));
}

TEST(StructureNumberedLikeAnObject, AnArrayMemberIsTheStructures) {
  for (const std::string_view kSide : {"s", "w.in", "h.s", "sa[1]"}) {
    EXPECT_EQ(RunBesideAnObject(std::format(
                  "  initial begin\n"
                  "    h = new; c = new; c.f = '{{7, 8, 9}};\n"
                  "    for (int i = 1; i < 9; i++) begin\n"
                  "      {0}.id = i;\n"
                  "      {0}.f = '{{i, 2, 3}};\n"
                  "      if ({0}.f[0] != i || c.f[0] != 7) bad++;\n"
                  "    end\n"
                  "    $display(\"%0d %0d %0d %0d %0d\", bad, {0}.f[0],\n"
                  "             {0}.f[2], c.f[0], c.f[2]);\n"
                  "  end\n"
                  "endmodule\n",
                  kSide)),
              "0 8 3 7 9\n")
        << kSide;
  }
}

TEST(StructureNumberedLikeAnObject, EachAssignmentAndReadUsesTheStructure) {
  EXPECT_EQ(RunBesideAnObject(
                "  initial begin\n"
                "    c = new; c.f = '{7, 8, 9};\n"
                "    for (int i = 1; i < 9; i++) begin\n"
                "      s.id = i;\n"
                "      s.f <= '{4, 5, 6};\n"
                "      #1 s.f[1] = i;\n"
                "      r = s.f;\n"
                "      if (r[0] != 4 || r[1] != i || c.f[1] != 8) bad++;\n"
                "    end\n"
                "    $display(\"%0d %0d %0d %0d %0d\", bad, r[1], s.f[2],\n"
                "             c.f[0], c.f[1]);\n"
                "  end\n"
                "endmodule\n"),
            "0 8 6 7 8\n");
}

TEST(StructureNumberedLikeAnObject, AMemberPassedByReferenceIsTheStructures) {
  EXPECT_EQ(RunBesideAnObject("  function automatic void add(ref int v);\n"
                              "    v = v + 5;\n"
                              "  endfunction\n"
                              "  initial begin\n"
                              "    c = new; c.x = 3;\n"
                              "    for (int i = 1; i < 9; i++) begin\n"
                              "      s.id = i;\n"
                              "      add(s.x);\n"
                              "    end\n"
                              "    $display(\"%0d %0d\", s.x, c.x);\n"
                              "    add(c.x);\n"
                              "    $display(\"%0d %0d\", s.x, c.x);\n"
                              "  end\n"
                              "endmodule\n"),
            "40 3\n40 8\n");
}

TEST(StructureNumberedLikeAnObject, ALocalHandleHidingAStructureNamesAnObject) {
  EXPECT_EQ(RunBesideAnObject("  task automatic fill();\n"
                              "    C s;\n"
                              "    s = c;\n"
                              "    s.f = '{4, 5, 6};\n"
                              "  endtask\n"
                              "  initial begin\n"
                              "    c = new; fill();\n"
                              "    $display(\"%0d %0d %0d\", c.f[0], c.f[2],\n"
                              "             s.f[0]);\n"
                              "  end\n"
                              "endmodule\n"),
            "4 6 0\n");
}

constexpr std::string_view kUnitClasses =
    "class C; int z = 7; function int f(); return z + 1; endfunction endclass\n"
    "class V #(int W = 1); logic [W-1:0] x; endclass\n";

void ExpectForEachSpelling(std::string_view declared, std::string_view run,
                           std::string_view output) {
  for (std::string_view scope : {"", "$unit::"}) {
    std::string member(declared);
    member.replace(member.find('@'), 1, scope);
    EXPECT_EQ(RunClean(std::string(kUnitClasses)
                           .append(member)
                           .append("  initial begin ")
                           .append(run)
                           .append(" end\nendmodule\n")),
              output)
        << member;
  }
}

TEST(UnitClassMemberOfAStructure, AnObjectMadeInItIsReadWrittenAndCalled) {
  ExpectForEachSpelling(
      "module m; typedef struct { @C c; int a; } t; t v;\n",
      "v.a = 3; v.c = new; $write(\"%0d %0d \", v.c.z, v.c.f());"
      " v.c.z = 20; $display(\"%0d %0d %0d\", v.c.z, v.c.f(), v.a);",
      "7 8 20 21 3\n");
}

TEST(UnitClassMemberOfAStructure, AHandleAssignedToItReachesItsObject) {
  ExpectForEachSpelling(
      "module m; typedef struct { @C c; int a; } t; t v; C l = new;\n",
      "$write(\"%0d \", v.c == null); l.z = 5; v.c = l; v.c.z += 1;"
      " $display(\"%0d %0d\", v.c.z, l.z);",
      "1 6 6\n");
}

TEST(UnitClassMemberOfAStructure, TheStructureMayStandAnywhere) {
  constexpr std::string_view kRun = "v.c = new; $display(\"%0d\", v.c.z);";
  ExpectForEachSpelling("module m; struct { @C c; int a; } v;\n", kRun, "7\n");
  ExpectForEachSpelling("typedef struct { @C c; int a; } t;\nmodule m; t v;\n",
                        kRun, "7\n");
  ExpectForEachSpelling("module m; typedef struct { @C c; int a; } t;\n",
                        "automatic t v; v.c = new; $display(\"%0d\", v.c.z);",
                        "7\n");
  ExpectForEachSpelling(
      "module m; typedef struct { @C c; int a; } t;\n"
      "  class H; t v; endclass H h = new; C l;\n",
      "h.v.c = new; l = h.v.c; $display(\"%0d\", l.z);", "7\n");
  ExpectForEachSpelling(
      "module m; typedef struct { @C c; int a; } s;\n"
      "  typedef struct { s x; int b; } t; t v;\n",
      "v.x.c = new; v.b = 4; $display(\"%0d %0d\", v.x.c.z, v.b);", "7 4\n");
}

TEST(UnitClassMemberOfAStructure, AParameterizedClassKeepsItsArgument) {
  ExpectForEachSpelling(
      "module m; typedef struct { @V #(4) c; int a; } t;"
      " t v;\n",
      "v.c = new; v.c.x = '1; $display(\"%0d\", v.c.x);", "15\n");
  ExpectForEachSpelling("module m; typedef struct { @V c; int a; } t; t v;\n",
                        "v.c = new; v.c.x = '1; $display(\"%0d\", v.c.x);",
                        "1\n");
}

TEST(UnitClassMemberOfAStructure, AnArrayOfHandlesReachesEachObject) {
  ExpectForEachSpelling(
      "module m; typedef struct { @C c [2]; int a; } t; t v; C l;\n",
      "v.c[0] = new; v.c[1] = new; v.c[1].z = 9; l = v.c[1];"
      " $display(\"%0d %0d %0d\", l.z, v.c[0].f(), v.c[1].f());",
      "9 8 10\n");
}

struct Design {
  std::string_view source;
  std::string_view output;
};

void ExpectOutputs(std::span<const Design> designs) {
  for (const Design& design : designs) {
    EXPECT_EQ(RunClean(std::string(design.source)), design.output)
        << design.source;
  }
}

TEST(UnitClassMemberOfAStructure, AnAssignedHandleReachesTheObjectItNames) {
  constexpr Design kDesigns[] = {
      {R"(class C; int z = 7; endclass
module top; typedef struct {C c; int a;} t;
  class H; t v; endclass H h = new; C l = new; C r;
  initial begin h.v.c = l; r = h.v.c;
    $display("%0d %0d", r == null, r == null ? -1 : r.z); end
endmodule
)",
       "0 7\n"},
      {R"(class C; int z = 7; endclass
module top; typedef struct {C c [2]; int a;} t; t v; C l = new; C r;
  initial begin v.c[1] = l; r = v.c[1];
    $display("%0d %0d", r == null, r == null ? -1 : r.z); end
endmodule
)",
       "0 7\n"},
      {R"(class C; function int f(); return 7; endfunction endclass
module top; typedef struct {C c [2]; int a;} t; t v; C l = new;
  initial begin v.c[1] = l; $display("%0d", v.c[1].f()); end
endmodule
)",
       "7\n"},
      {R"(class C; int z = 7; endclass
module top; typedef struct {C c [2]; int a;} t; t v; C l = new;
  initial begin v.c[1] = l; v.c[1].z = 3; $display("%0d", l.z); end
endmodule
)",
       "3\n"},
      {R"(class C; function int f(); return 7; endfunction endclass
module top; typedef struct {C c; int a;} t;
  class H; t v; endclass H h = new; C l = new;
  initial begin h.v.c = l; $display("%0d", h.v.c.f()); end
endmodule
)",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(UnitClassMemberOfAStructure,
     AnObjectIsReadInAMethodAndInAnArrayOfStructures) {
  constexpr Design kDesigns[] = {
      {R"(class C; int z = 7; endclass
module top; typedef struct {C c; int a;} t;
  class H; t v;
    function int f(); v.c = new; return v.c.z; endfunction
  endclass H h = new;
  initial $display("%0d", h.f());
endmodule
)",
       "7\n"},
      {R"(class C; int z = 7; endclass
module top; typedef struct {C c; int a;} r; typedef r t [2]; t v;
  initial begin v[1].c = new; $display("%0d", v[1].c.z); end
endmodule
)",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(UnitClassMemberOfAStructure,
     DISABLED_APropertyIsReadBehindAnObjectsStructureOrAMembersElement) {
  constexpr Design kDesigns[] = {
      {R"(class C; int z = 7; endclass
module top; typedef struct {C c; int a;} t;
  class H; t v; endclass H h = new;
  initial begin h.v.c = new; $display("%0d", h.v.c.z); end
endmodule
)",
       "7\n"},
      {R"(class C; int z = 7; endclass
typedef struct {C c; int a;} t;
class H; t v; endclass
module top; H h = new;
  initial begin h.v.c = new; $display("%0d", h.v.c.z); end
endmodule
)",
       "7\n"},
      {R"(class C; int z = 7; endclass
module top;
  class H; struct {C c; int a;} v; endclass H h = new;
  initial begin h.v.c = new; $display("%0d", h.v.c.z); end
endmodule
)",
       "7\n"},
      {R"(class C; int z = 7; endclass
module top; typedef struct {C c [2]; int a;} t; t v;
  initial begin v.c[1] = new; $display("%0d", v.c[1].z); end
endmodule
)",
       "7\n"},
      {R"(class C; int z = 7; endclass
typedef struct {C c [2]; int a;} t;
module top; t v;
  initial begin v.c[1] = new; $display("%0d", v.c[1].z); end
endmodule
)",
       "7\n"},
      {R"(class C; int z = 7; endclass
module top; typedef struct {C c [2]; int a;} t;
  initial begin automatic t v; v.c[1] = new; $display("%0d", v.c[1].z); end
endmodule
)",
       "7\n"},
      {R"(class C; int z = 7; endclass
module top; typedef struct {C c [$]; int a;} t; t v; C l = new;
  initial begin v.c.push_back(l); $display("%0d", v.c[0].z); end
endmodule
)",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(ClassPropertyStructureSim,
     DISABLED_AMembersArrayIsReachedThroughTwoHandles) {
  EXPECT_EQ(
      RunClean(
          "module top;\n"
          "  class K;\n"
          "    struct {int d []; int q [$]; int s [string]; int a [2];} v;\n"
          "  endclass\n"
          "  class G;\n"
          "    K k = new;\n"
          "  endclass\n"
          "  G g = new;\n"
          "  initial begin\n"
          "    g.k.v.d = new[3];\n"
          "    g.k.v.d[2] = 9;\n"
          "    g.k.v.q.push_back(6);\n"
          "    g.k.v.q.push_back(7);\n"
          "    g.k.v.s[\"one\"] = 5;\n"
          "    g.k.v.a[1] = 4;\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", g.k.v.d.size(), "
          "g.k.v.d[2], g.k.v.q.size(), g.k.v.q[1], g.k.v.s.num(), "
          "g.k.v.s[\"one\"], g.k.v.a[1], g.k.v.a[0]);\n"
          "  end\n"
          "endmodule\n"),
      "3 9 2 7 1 5 4 0\n");
}

TEST(ClassPropertyStructureSim,
     DISABLED_AnArrayOfStructuresIsReachedThroughAnElementsHandle) {
  EXPECT_EQ(RunClean(R"(class C;
  int past [$] = '{4, 6};
endclass
typedef struct { C h; byte n; } cell_t;
typedef struct { cell_t cs [2]; } box_t;
class H;
  box_t st;
endclass
module t;
  H ha [2];
  H o;
  C a;
  initial begin
    a = new;
    o = new;
    o.st.cs[1].h = a;
    ha[1] = o;
    ha[1].st.cs[1].h.past.push_back(7);
    a.past[0] = 9;
    $display("%0d %0d %0d", ha[1].st.cs[1].h.past.size(), a.past[2],
        ha[1].st.cs[1].h.past[0]);
  end
endmodule
)"),
            "3 7 9\n");
}

TEST(ClassPropertyStructureSim,
     DISABLED_AMembersArrayIsReachedInAMethodOfTheOuterClass) {
  EXPECT_EQ(
      RunClean("package q;\n"
               "  typedef logic [1:0] b_t;\n"
               "  class K #(type P = int);\n"
               "    P v;\n"
               "  endclass\n"
               "  class G;\n"
               "    K #(struct {int d []; int q [$:b_t'(6)]; int s [string]; "
               "int a [b_t'(6)];}) k = new;\n"
               "    function void fill();\n"
               "      k.v.d = new[3];\n"
               "      k.v.q.push_back(6);\n"
               "      k.v.q.push_back(7);\n"
               "      k.v.s[\"one\"] = 1;\n"
               "      k.v.a[1] = 5;\n"
               "    endfunction\n"
               "  endclass\n"
               "endpackage\n"
               "module top;\n"
               "  q::G g = new;\n"
               "  initial begin\n"
               "    g.fill();\n"
               "    $display(\"%0d %0d %0d %0d %0d\", g.k.v.d.size(), "
               "g.k.v.q.size(), g.k.v.q[1], g.k.v.s.num(), $bits(g.k.v.a));\n"
               "  end\n"
               "endmodule\n"),
      "3 2 7 1 64\n");
}

TEST(StructureElementsOfAMember, TakeAPatternAndAreReadWhole) {
  EXPECT_EQ(RunClean(R"(module t;
  typedef struct { int p; int q; } e_t;
  typedef struct { e_t q [$]; int n; } d_t;
  d_t x;
  e_t e;
  initial begin
    x.q.push_back('{3, 4});
    e = x.q[0];
    $display("%0d %0d %0d", x.q.size(), e.p, e.q);
  end
endmodule
)"),
            "1 3 4\n");
  EXPECT_EQ(RunClean(R"(module t;
  typedef struct { int p; int q; } e_t;
  typedef struct { e_t c [2]; int n; } d_t;
  d_t x;
  initial begin
    x.c[1] = '{3, 4};
    $display("%0d %0d", x.c[1].p, x.c[1].q);
  end
endmodule
)"),
            "3 4\n");
  EXPECT_EQ(RunClean(R"(module t;
  typedef struct { int p; int q; } e_t;
  typedef struct { e_t a [string]; int n; } d_t;
  d_t x;
  initial begin
    x.a["k"] = '{3, 4};
    $display("%0d %0d", x.a["k"].p, x.a["k"].q);
  end
endmodule
)"),
            "3 4\n");
  EXPECT_EQ(RunClean(R"(module t;
  typedef struct { int p; int q; } e_t;
  e_t q [$];
  initial begin
    q.push_back('{3, 4});
    $display("%0d %0d %0d", q.size(), q[0].p, q[0].q);
  end
endmodule
)"),
            "1 3 4\n");
}

TEST(StructureElementsOfAMember,
     GiveAndTakeTheirMembersInAQueueAndADynamicArray) {
  EXPECT_EQ(RunClean(R"(module t;
  typedef struct { int p; int q; } e_t;
  typedef struct { e_t q [$]; int n; } d_t;
  d_t x;
  initial begin
    x.q.push_back('{3, 4});
    x.q.push_back('{5, 6});
    $display("%0d %0d %0d, %0d %0d", x.q.size(), x.q[0].p, x.q[0].q, x.q[1].p,
        x.q[1].q);
  end
endmodule
)"),
            "2 3 4, 5 6\n");
  EXPECT_EQ(RunClean(R"(module t;
  typedef struct { int p; int q; } e_t;
  typedef struct { e_t q [$]; int n; } d_t;
  d_t x;
  e_t e;
  initial begin
    e = '{3, 4};
    x.q.push_back(e);
    $display("%0d %0d %0d", x.q.size(), x.q[0].p, x.q[0].q);
  end
endmodule
)"),
            "1 3 4\n");
  EXPECT_EQ(RunClean(R"(module t;
  typedef struct { int p; int q; } e_t;
  typedef struct { e_t d []; int n; } d_t;
  d_t x;
  initial begin
    x.d = new[2];
    x.d[1].p = 3;
    x.d[1].q = 4;
    $display("%0d %0d %0d", x.d.size(), x.d[1].p, x.d[1].q);
  end
endmodule
)"),
            "2 3 4\n");
}

TEST(ElementBehindAnIndexedScopeSim,
     APackedMemberOfABlocksElementIsReadAndWritten) {
  EXPECT_EQ(RunClean(R"(module t;
  typedef struct packed { bit [3:0] a; bit [3:0] b; } p_t;
  for (genvar i = 0; i < 2; i++) begin : g
    p_t k [2];
  end
  initial begin
    g[1].k[1] = 8'h34;
    g[1].k[0].b = 7;
    $display("%0h %0h, %0h %h", g[1].k[1].a, g[1].k[1].b, g[1].k[0].b,
        g[1].k[0]);
  end
endmodule
)"),
            "3 4, 7 07\n");
}

TEST(ElementBehindAnIndexedScopeSim,
     AnUnpackedMemberOfABlocksElementIsReadAndWritten) {
  EXPECT_EQ(RunClean(R"(module t;
  typedef struct { int a; int b; } u_t;
  for (genvar i = 0; i < 2; i++) begin : g
    u_t k [2];
  end
  initial begin
    g[1].k[1].a = 3;
    g[1].k[1].b = 4;
    $display("%0d %0d", g[1].k[1].a, g[1].k[1].b);
  end
endmodule
)"),
            "3 4\n");
}

TEST(ElementBehindAnIndexedScopeSim,
     AnArrayOfInstancesGivesItsElementsMembers) {
  EXPECT_EQ(RunClean(R"(typedef struct packed { bit [3:0] a; bit [3:0] b; } p_t;
module sub;
  p_t k [2];
endmodule
module t;
  sub x [1:0] ();
  initial begin
    x[1].k[1] = 8'h34;
    x[1].k[0].b = 7;
    $display("%0h %0h, %0h %h", x[1].k[1].a, x[1].k[1].b, x[1].k[0].b,
        x[1].k[0]);
  end
endmodule
)"),
            "3 4, 7 07\n");
}

TEST(ElementBehindAnIndexedScopeSim,
     AnInstanceInABlockGivesItsElementsMembers) {
  EXPECT_EQ(RunClean(R"(typedef struct packed { bit [3:0] a; bit [3:0] b; } p_t;
module sub;
  p_t k [2];
endmodule
module t;
  for (genvar i = 0; i < 2; i++) begin : g
    sub x ();
  end
  initial begin
    g[1].x.k[1] = 8'h34;
    g[1].x.k[0].b = 7;
    $display("%0h %0h, %0h %h", g[1].x.k[1].a, g[1].x.k[1].b, g[1].x.k[0].b,
        g[1].x.k[0]);
  end
endmodule
)"),
            "3 4, 7 07\n");
}

TEST(ElementBehindAnIndexedScopeSim,
     ABlockWithoutAnIndexAndAPlainVariableDoSoToo) {
  EXPECT_EQ(RunClean(R"(module t;
  typedef struct packed { bit [3:0] a; bit [3:0] b; } p_t;
  if (1) begin : g
    p_t k [2];
  end
  initial begin
    g.k[1] = 8'h34;
    g.k[0].b = 7;
    $display("%0h %0h, %0h %h", g.k[1].a, g.k[1].b, g.k[0].b, g.k[0]);
  end
endmodule
)"),
            "3 4, 7 07\n");
  EXPECT_EQ(RunClean(R"(module t;
  typedef struct packed { bit [3:0] a; bit [3:0] b; } p_t;
  for (genvar i = 0; i < 2; i++) begin : g
    p_t v, w;
  end
  initial begin
    g[1].v = 8'h34;
    g[1].w.b = 7;
    $display("%0h %0h, %0h %h", g[1].v.a, g[1].v.b, g[1].w.b, g[1].w);
  end
endmodule
)"),
            "3 4, 7 07\n");
}

TEST(StructureElementsOfAMember, AreReadAndWrittenInEveryKindOfArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  typedef struct { int a; byte b; } e_t;
  typedef struct { e_t d[]; e_t q[$]; } st;
  class C;
    st s;
  endclass
  st s, sa[2];
  C o;
  e_t e;
  initial begin
    s.d = new[2];
    s.d[1].a = 5;
    s.d[1].b = 6;
    s.d[0].a = 7;
    $display("%0d %0d %0d", s.d[1].a, s.d[1].b, s.d[0].a);
    s.d[1] = '{7, 8};
    e = s.d[1];
    $display("%0d %0d %0d %0d", s.d[1].a, s.d[1].b, e.a, e.b);
    s.q.push_back('{1, 2});
    s.q[0].a = 3;
    $display("%0d %0d", s.q[0].a, s.q[0].b);
    o = new;
    o.s.d = new[2];
    o.s.d[1].a = 5;
    o.s.d[1].b = 6;
    o.s.q.push_back('{8, 8});
    o.s.q[0].a = 9;
    $display("%0d %0d %0d", o.s.d[1].a, o.s.d[1].b, o.s.q[0].a);
    sa[0].d = new[2];
    sa[0].d[1].a = 10;
    $display("%0d %0d", sa[0].d[1].a, sa[1].d.size());
    $display("%0d", s.d[5].a);
  end
endmodule
)",
                       f),
            "5 6 7\n"
            "7 8 7 8\n"
            "3 2\n"
            "5 6 9\n"
            "10 0\n"
            "0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StructureElementsOfAMember, GiveTheirInnerStructureToAVariable) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  typedef struct { int x; int y; } pair;
  typedef struct { pair p; int k; } item;
  typedef struct { item v[2]; } holder;
  class C;
    holder h;
  endclass
  C c;
  pair one;
  initial begin
    c = new;
    c.h.v[1].p = '{3, 4};
    one = c.h.v[1].p;
    $display("%0d %0d", one.x, one.y);
  end
endmodule
)",
                       f),
            "3 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
