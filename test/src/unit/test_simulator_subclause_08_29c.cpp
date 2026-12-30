#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "simulator/class_handle.h"
#include "simulator/class_object.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

std::string ClearedByACollection(
    SimFixture& f, std::initializer_list<std::string_view> references) {
  f.ctx.CollectGarbage();
  std::string cleared;
  for (std::string_view name : references) {
    const uint64_t kHandle = f.ctx.FindVariable(name)->value.ToUint64();
    if (f.ctx.FindWeakReferenceByHandle(kHandle)->Get() == kNullClassHandle)
      cleared += std::string(name) + " ";
  }
  return cleared;
}

TEST(ClassGcSim, UnreferencedCycleAndSelfReferenceAreReclaimed) {
  {
    SimFixture f;
    std::string out = RunCapture(
        "class N; N n; endclass\n"
        "module t;\n"
        "  N a, b, o, z;\n"
        "  weak_reference #(N) wa, wb, wo;\n"
        "  initial begin\n"
        "    a = new; b = new; a.n = b; b.n = a;\n"
        "    o = new; o.n = o;\n"
        "    wa = new(a); wb = new(b); wo = new(o);\n"
        "    a = null; b = null; o = null;\n"
        "    repeat (4) begin #1 repeat (50) z = new; end\n"
        "    $display(\"%0d %0d %0d\", wa.get() == null, wb.get() == null, "
        "wo.get() == null);\n"
        "  end\n"
        "endmodule\n",
        f);
    EXPECT_FALSE(f.diag.HasErrors());
    EXPECT_EQ(out, "1 1 1\n");
  }
  {
    SimFixture f;
    std::string out = RunCapture(
        "class N; N n; endclass\n"
        "module t;\n"
        "  N z;\n"
        "  weak_reference #(N) wa, wb, wo;\n"
        "  initial begin\n"
        "    begin\n"
        "      automatic N a = new;\n"
        "      automatic N b = new;\n"
        "      automatic N o = new;\n"
        "      a.n = b; b.n = a; o.n = o;\n"
        "      wa = new(a); wb = new(b); wo = new(o);\n"
        "      a = null; b = null; o = null;\n"
        "    end\n"
        "    repeat (4) begin #1 repeat (50) z = new; end\n"
        "    $display(\"%0d %0d %0d\", wa.get() == null, wb.get() == null, "
        "wo.get() == null);\n"
        "  end\n"
        "endmodule\n",
        f);
    EXPECT_FALSE(f.diag.HasErrors());
    EXPECT_EQ(out, "1 1 1\n");
  }
}

TEST(ClassGcSim, LocalOfAFinishedProcessOrReturnedTaskIsReclaimed) {
  SimFixture f;
  std::string out = RunCapture(
      "class C; int x = 7; endclass\n"
      "module t;\n"
      "  C z;\n"
      "  weak_reference #(C) wp, wt;\n"
      "  task automatic make();\n"
      "    C c = new;\n"
      "    wt = new(c);\n"
      "  endtask\n"
      "  initial begin\n"
      "    automatic C c = new;\n"
      "    wp = new(c);\n"
      "  end\n"
      "  initial begin\n"
      "    make();\n"
      "    repeat (4) begin #1 repeat (50) z = new; end\n"
      "    $display(\"%0d %0d\", wp.get() == null, wt.get() == null);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "1 1\n");
}

TEST(ClassGcSim, LocalOfAProcessStoppedByDisableForkIsReclaimed) {
  SimFixture f;
  std::string out = RunCapture(
      "class C; int x = 7; endclass\n"
      "module t;\n"
      "  C z;\n"
      "  weak_reference #(C) wf;\n"
      "  initial begin\n"
      "    fork\n"
      "      begin\n"
      "        automatic C c = new;\n"
      "        wf = new(c);\n"
      "        #100;\n"
      "      end\n"
      "    join_none\n"
      "    #1 disable fork;\n"
      "  end\n"
      "  initial begin\n"
      "    repeat (5) begin #1 repeat (50) z = new; end\n"
      "    $display(\"%0d\", wf.get() == null);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "1\n");
}

TEST(ClassGcSim, LocalOfAKilledProcessOrDisabledBlockIsReclaimed) {
  {
    SimFixture f;
    std::string out = RunCapture(
        "class C; int x = 7; endclass\n"
        "module t;\n"
        "  C z;\n"
        "  process p;\n"
        "  weak_reference #(C) wk;\n"
        "  initial begin\n"
        "    fork\n"
        "      begin\n"
        "        automatic C c = new;\n"
        "        wk = new(c);\n"
        "        p = process::self();\n"
        "        #100;\n"
        "      end\n"
        "    join_none\n"
        "    #1 p.kill();\n"
        "  end\n"
        "  initial begin\n"
        "    repeat (5) begin #1 repeat (50) z = new; end\n"
        "    $display(\"%0d %0d\", wk.get() == null, p.status() == "
        "process::KILLED);\n"
        "  end\n"
        "endmodule\n",
        f);
    EXPECT_FALSE(f.diag.HasErrors());
    EXPECT_EQ(out, "1 1\n");
  }
  {
    SimFixture f;
    std::string out = RunCapture(
        "class C; int x = 7; endclass\n"
        "module t;\n"
        "  C z;\n"
        "  weak_reference #(C) wd;\n"
        "  initial begin\n"
        "    begin : blk\n"
        "      automatic C c = new;\n"
        "      wd = new(c);\n"
        "      #100;\n"
        "    end\n"
        "  end\n"
        "  initial #1 disable blk;\n"
        "  initial begin\n"
        "    repeat (5) begin #1 repeat (50) z = new; end\n"
        "    $display(\"%0d\", wd.get() == null);\n"
        "  end\n"
        "endmodule\n",
        f);
    EXPECT_FALSE(f.diag.HasErrors());
    EXPECT_EQ(out, "1\n");
  }
}

TEST(ClassGcSim, DroppedShallowCopyIsReclaimed) {
  SimFixture f;
  std::string out = RunCapture(
      "class C; int x = 7; endclass\n"
      "module t;\n"
      "  C a, b, z;\n"
      "  weak_reference #(C) w;\n"
      "  initial begin\n"
      "    a = new;\n"
      "    b = new a;\n"
      "    w = new(b);\n"
      "    b = null;\n"
      "    repeat (4) begin #1 repeat (50) z = new; end\n"
      "    $display(\"%0d %0d\", w.get() == null, a.x);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "1 7\n");
}

TEST(ClassGcSim, DroppedBuiltInClassObjectsAreReclaimed) {
  {
    SimFixture f;
    std::string out = RunCapture(
        "class C; int x = 7; endclass\n"
        "module t;\n"
        "  C o, z;\n"
        "  mailbox m;\n"
        "  semaphore s;\n"
        "  weak_reference #(C) w;\n"
        "  weak_reference #(mailbox) wm;\n"
        "  weak_reference #(semaphore) ws;\n"
        "  weak_reference #(weak_reference #(C)) ww;\n"
        "  initial begin\n"
        "    o = new;\n"
        "    m = new;\n"
        "    s = new;\n"
        "    w = new(o);\n"
        "    wm = new(m);\n"
        "    ws = new(s);\n"
        "    ww = new(w);\n"
        "    m = null;\n"
        "    s = null;\n"
        "    w = null;\n"
        "    repeat (4) begin #1 repeat (50) z = new; end\n"
        "    $display(\"%0d %0d %0d\", wm.get() == null, ws.get() == null, "
        "ww.get() == null);\n"
        "  end\n"
        "endmodule\n",
        f);
    EXPECT_FALSE(f.diag.HasErrors());
    EXPECT_EQ(out, "1 1 1\n");
  }
  {
    SimFixture f;
    std::string out = RunCapture(
        "class C; int x = 7; endclass\n"
        "module t;\n"
        "  C z;\n"
        "  process p;\n"
        "  weak_reference #(process) wp;\n"
        "  initial begin\n"
        "    fork\n"
        "      begin\n"
        "        p = process::self();\n"
        "      end\n"
        "    join\n"
        "    wp = new(p);\n"
        "    p = null;\n"
        "    repeat (4) begin #1 repeat (50) z = new; end\n"
        "    $display(\"%0d\", wp.get() == null);\n"
        "  end\n"
        "endmodule\n",
        f);
    EXPECT_FALSE(f.diag.HasErrors());
    EXPECT_EQ(out, "1\n");
  }
}

TEST(ClassGcSim, IntegerEqualToAnObjectsIdDoesNotKeepIt) {
  SimFixture f;
  std::string out = RunCapture(
      "class C;\n"
      "endclass\n"
      "module t;\n"
      "  C o;\n"
      "  longint k;\n"
      "  int n;\n"
      "  weak_reference #(C) w;\n"
      "  initial begin\n"
      "    o = new;\n"
      "    w = new(o);\n"
      "    k = weak_reference #(C)::get_id(o);\n"
      "    n = k;\n"
      "    o = null;\n"
      "    $display(\"%0d\", k != 0);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "1\n");
  EXPECT_EQ(ClearedByACollection(f, {"w"}), "w ");
}

TEST(ClassGcSim, IntegerEqualToAnObjectsIdKeepsNothingWhereverItIsStored) {
  SimFixture f;
  std::string out = RunCapture(
      "class C;\n"
      "endclass\n"
      "class K;\n"
      "  longint id;\n"
      "endclass\n"
      "module t;\n"
      "  C o;\n"
      "  K p;\n"
      "  longint q[$];\n"
      "  longint a[int];\n"
      "  int seen[longint];\n"
      "  struct { C h; longint id; } s;\n"
      "  weak_reference #(C) wl, wp, wq, wa, wi, ws, wh;\n"
      "  initial begin\n"
      "    automatic longint l;\n"
      "    o = new;\n"
      "    wl = new(o);\n"
      "    l = weak_reference #(C)::get_id(o);\n"
      "    o = new;\n"
      "    wp = new(o);\n"
      "    p = new;\n"
      "    p.id = weak_reference #(C)::get_id(o);\n"
      "    o = new;\n"
      "    wq = new(o);\n"
      "    q.push_back(weak_reference #(C)::get_id(o));\n"
      "    o = new;\n"
      "    wa = new(o);\n"
      "    a[0] = weak_reference #(C)::get_id(o);\n"
      "    o = new;\n"
      "    wi = new(o);\n"
      "    seen[weak_reference #(C)::get_id(o)] = 1;\n"
      "    o = new;\n"
      "    ws = new(o);\n"
      "    s.h = new;\n"
      "    wh = new(s.h);\n"
      "    s.id = weak_reference #(C)::get_id(o);\n"
      "    o = null;\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", l != 0, p.id != 0, q[0] != "
      "0,\n"
      "             a[0] != 0, seen.num() == 1, s.id != 0);\n"
      "    wait (0);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "1 1 1 1 1 1\n");
  EXPECT_EQ(ClearedByACollection(f, {"wl", "wp", "wq", "wa", "wi", "ws"}),
            "wl wp wq wa wi ws ");
  EXPECT_EQ(ClearedByACollection(f, {"wh"}), "");
}

TEST(ClassGcSim, ABuiltInObjectIsKeptByAStructuresHandleAndNotByAnInteger) {
  SimFixture f;
  std::string out = RunCapture(
      "class C;\n"
      "endclass\n"
      "module t;\n"
      "  C z;\n"
      "  mailbox #(int) mb = new;\n"
      "  semaphore s = new;\n"
      "  struct { mailbox #(int) mb; semaphore s; int i; } held;\n"
      "  weak_reference #(mailbox #(int)) wm, wh;\n"
      "  weak_reference #(semaphore) ws, wt;\n"
      "  longint km, ks;\n"
      "  initial begin\n"
      "    wm = new(mb);\n"
      "    ws = new(s);\n"
      "    km = weak_reference #(mailbox #(int))::get_id(mb);\n"
      "    ks = weak_reference #(semaphore)::get_id(s);\n"
      "    mb = null;\n"
      "    s = null;\n"
      "    held.mb = new;\n"
      "    held.s = new;\n"
      "    wh = new(held.mb);\n"
      "    wt = new(held.s);\n"
      "    #10;\n"
      "    $display(\"%0d %0d\", km != 0, ks != 0);\n"
      "    $display(\"%0d %0d\", wh.get() == held.mb, wt.get() == held.s);\n"
      "  end\n"
      "  initial repeat (5) begin\n"
      "    #1 repeat (50) z = new;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "1 1\n1 1\n");
  EXPECT_EQ(ClearedByACollection(f, {"wm", "ws"}), "wm ws ");
  EXPECT_EQ(ClearedByACollection(f, {"wh", "wt"}), "");
}

TEST(ClassGcSim, PendingNonblockingAssignmentToAMemberKeepsItsObject) {
  {
    SimFixture f;
    std::string out = RunCapture(
        "class C; int x; static int s; int a[2]; logic [7:0] v; int q[$]; C "
        "inner; task t(); x <= #5 3; endtask endclass\n"
        "module m;\n"
        "  C o, z;\n"
        "  weak_reference #(C) w, wi;\n"
        "  initial begin\n"
        "    o = new;\n"
        "    w = new(o);\n"
        "    o.x <= #5 3;\n"
        "    o = null;\n"
        "  end\n"
        "  initial begin\n"
        "    #1 repeat (50) z = new;\n"
        "    #3 $display(\"%0d\", w.get() != null);\n"
        "    #2 $display(\"%0d\", w.get().x);\n"
        "  end\n"
        "endmodule\n",
        f);
    EXPECT_FALSE(f.diag.HasErrors());
    EXPECT_EQ(out, "1\n3\n");
  }
  {
    SimFixture f;
    std::string out = RunCapture(
        "class C; int x; static int s; int a[2]; logic [7:0] v; int q[$]; C "
        "inner; task t(); x <= #5 3; endtask endclass\n"
        "module m;\n"
        "  C o, z;\n"
        "  weak_reference #(C) w, wi;\n"
        "  initial begin\n"
        "    o = new;\n"
        "    w = new(o);\n"
        "    o.t();\n"
        "    o = null;\n"
        "  end\n"
        "  initial begin\n"
        "    #1 repeat (50) z = new;\n"
        "    #3 $display(\"%0d\", w.get() != null);\n"
        "    #2 $display(\"%0d\", w.get().x);\n"
        "  end\n"
        "endmodule\n",
        f);
    EXPECT_FALSE(f.diag.HasErrors());
    EXPECT_EQ(out, "1\n3\n");
  }
  {
    SimFixture f;
    std::string out = RunCapture(
        "class C; int x; static int s; int a[2]; logic [7:0] v; int q[$]; C "
        "inner; task t(); x <= #5 3; endtask endclass\n"
        "module m;\n"
        "  C o, z;\n"
        "  weak_reference #(C) w, wi;\n"
        "  initial begin\n"
        "    o = new;\n"
        "    w = new(o);\n"
        "    o.inner = new;\n"
        "    wi = new(o.inner);\n"
        "    o.inner.x <= #5 3;\n"
        "    o = null;\n"
        "  end\n"
        "  initial begin\n"
        "    #1 repeat (50) z = new;\n"
        "    #3 $display(\"%0d\", wi.get() != null);\n"
        "    #2 $display(\"%0d\", wi.get().x);\n"
        "  end\n"
        "endmodule\n",
        f);
    EXPECT_FALSE(f.diag.HasErrors());
    EXPECT_EQ(out, "1\n3\n");
  }
}

TEST(ClassGcSim, PendingNonblockingAssignmentToASelectOfAMemberKeepsItsObject) {
  SimFixture f;
  std::string out = RunCapture(
      "class C; int x; static int s; int a[2]; logic [7:0] v; int q[$]; C "
      "inner; task t(); x <= #5 3; endtask endclass\n"
      "module m;\n"
      "  C o, z;\n"
      "  weak_reference #(C) w, wi;\n"
      "  initial begin\n"
      "    o = new;\n"
      "    w = new(o);\n"
      "    o.a[1] <= #5 3;\n"
      "    o.v[3:0] <= #5 4'h1;\n"
      "    o = null;\n"
      "  end\n"
      "  initial begin\n"
      "    #1 repeat (50) z = new;\n"
      "    #3 $display(\"%0d\", w.get() != null);\n"
      "    #2 $display(\"%0d\", w.get().a[1] * 10 + w.get().v[3:0]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "1\n31\n");
}

TEST(ClassGcSim, PendingAssignmentToAStaticPropertyOrALandedOneKeepsNothing) {
  {
    SimFixture f;
    std::string out = RunCapture(
        "class C; int x; static int s; int a[2]; logic [7:0] v; int q[$]; C "
        "inner; task t(); x <= #5 3; endtask endclass\n"
        "module m;\n"
        "  C o, z;\n"
        "  weak_reference #(C) w, wi;\n"
        "  initial begin\n"
        "    o = new;\n"
        "    w = new(o);\n"
        "    o.s <= #5 3;\n"
        "    o = null;\n"
        "  end\n"
        "  initial begin\n"
        "    #1 repeat (50) z = new;\n"
        "    #3 $display(\"%0d\", w.get() == null);\n"
        "    #2 $display(\"%0d\", C::s);\n"
        "  end\n"
        "endmodule\n",
        f);
    EXPECT_FALSE(f.diag.HasErrors());
    EXPECT_EQ(out, "1\n3\n");
  }
  {
    SimFixture f;
    std::string out = RunCapture(
        "class C; int x; static int s; int a[2]; logic [7:0] v; int q[$]; C "
        "inner; task t(); x <= #5 3; endtask endclass\n"
        "module m;\n"
        "  C o, z;\n"
        "  weak_reference #(C) w;\n"
        "  initial begin\n"
        "    o = new;\n"
        "    w = new(o);\n"
        "    o.x <= #5 3;\n"
        "    o = null;\n"
        "  end\n"
        "  initial begin\n"
        "    #7 repeat (50) z = new;\n"
        "    #1 $display(\"%0d\", w.get() == null);\n"
        "  end\n"
        "endmodule\n",
        f);
    EXPECT_FALSE(f.diag.HasErrors());
    EXPECT_EQ(out, "1\n");
  }
}

TEST(ClassGcSim, ObjectReturnedByAnAutomaticFunctionSurvives) {
  SimFixture f;
  std::string out = RunCapture(
      "class C; int x = 7; static function C make(); C r = new; return r; "
      "endfunction endclass\n"
      "module m;\n"
      "  C h1, h2, h3, z;\n"
      "  function automatic C make1(); C r = new; return r; endfunction\n"
      "  function automatic C make3(); make3 = new; endfunction\n"
      "  initial begin\n"
      "    h1 = make1();\n"
      "    h2 = C::make();\n"
      "    h3 = make3();\n"
      "    #10 $display(\"%0d %0d %0d\", h1.x, h2.x, h3.x);\n"
      "  end\n"
      "  initial repeat (5) begin #1 repeat (50) z = new; end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "7 7 7\n");
}

TEST(ClassGcSim, WeakReferenceKeepsNothingWhereverItIsHeld) {
  {
    SimFixture f;
    std::string out = RunCapture(
        "class C; int x = 7; endclass\n"
        "module m;\n"
        "  C o, h, z;\n"
        "  weak_reference #(C) w;\n"
        "  initial begin\n"
        "    o = new;\n"
        "    w = new(o);\n"
        "    o = null;\n"
        "    h = w.get();\n"
        "    #10 $display(\"%0d %0d\", h.x, w.get() == h);\n"
        "  end\n"
        "  initial repeat (5) begin #1 repeat (50) z = new; end\n"
        "endmodule\n",
        f);
    EXPECT_FALSE(f.diag.HasErrors());
    EXPECT_EQ(out, "7 1\n");
  }
  {
    SimFixture f;
    std::string out = RunCapture(
        "class C; int x = 7; endclass\n"
        "class H; weak_reference #(C) w; endclass\n"
        "module m;\n"
        "  C o, z;\n"
        "  H h;\n"
        "  initial begin\n"
        "    h = new;\n"
        "    o = new;\n"
        "    h.w = new(o);\n"
        "    o = null;\n"
        "    #10 $display(\"%0d\", h.w.get() == null);\n"
        "  end\n"
        "  initial repeat (5) begin #1 repeat (50) z = new; end\n"
        "endmodule\n",
        f);
    EXPECT_FALSE(f.diag.HasErrors());
    EXPECT_EQ(out, "1\n");
  }
  {
    SimFixture f;
    std::string out = RunCapture(
        "class C; int x = 7; C b; endclass\n"
        "module m;\n"
        "  C a, z;\n"
        "  weak_reference #(C) w, wb;\n"
        "  int r1;\n"
        "  initial begin\n"
        "    a = new;\n"
        "    a.b = new;\n"
        "    a.b.x = 8;\n"
        "    w = new(a);\n"
        "    wb = new(a.b);\n"
        "    a = null;\n"
        "    r1 = w.get().b.x;\n"
        "    #10 $display(\"%0d %0d %0d\", r1, w.get() == null, wb.get() == "
        "null);\n"
        "  end\n"
        "  initial repeat (5) begin #1 repeat (50) z = new; end\n"
        "endmodule\n",
        f);
    EXPECT_FALSE(f.diag.HasErrors());
    EXPECT_EQ(out, "8 1 1\n");
  }
}

TEST(ClassGcSim, WeakReferenceInAQueueElementIsClearedWithItsReferent) {
  SimFixture f;
  std::string out = RunCapture(
      "class C; int x = 7; endclass\n"
      "module m;\n"
      "  C o, z;\n"
      "  weak_reference #(C) wq[$];\n"
      "  weak_reference #(C) t;\n"
      "  initial begin\n"
      "    o = new;\n"
      "    t = new(o);\n"
      "    wq.push_back(t);\n"
      "    t = null;\n"
      "    o = null;\n"
      "    #10 $display(\"%0d\", wq[0].get() == null);\n"
      "  end\n"
      "  initial repeat (5) begin #1 repeat (50) z = new; end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "1\n");
}

TEST(ClassGcSim, HeldBuiltInReferentIsNotCleared) {
  SimFixture f;
  std::string out = RunCapture(
      "class C; int x = 7; endclass\n"
      "module m;\n"
      "  C o, z;\n"
      "  weak_reference #(C) w1;\n"
      "  weak_reference #(weak_reference #(C)) w2;\n"
      "  mailbox #(int) mb;\n"
      "  semaphore s;\n"
      "  weak_reference #(mailbox #(int)) wm;\n"
      "  weak_reference #(semaphore) ws;\n"
      "  initial begin\n"
      "    o = new;\n"
      "    w1 = new(o);\n"
      "    w2 = new(w1);\n"
      "    mb = new;\n"
      "    s = new;\n"
      "    wm = new(mb);\n"
      "    ws = new(s);\n"
      "    #10 $display(\"%0d %0d %0d\", w2.get() == w1, wm.get() == mb, "
      "ws.get() == s);\n"
      "  end\n"
      "  initial repeat (5) begin #1 repeat (50) z = new; end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "1 1 1\n");
}

TEST(ClassGcSim, AnEventDelayedAssignmentKeepsNothingOnceItHasLanded) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  bit clk;\n"
      "  int v;\n"
      "  class C;\n"
      "    int x = 7;\n"
      "    task run(); v <= @(posedge clk) x; endtask\n"
      "  endclass\n"
      "  C c, z;\n"
      "  weak_reference #(C) w;\n"
      "  initial begin\n"
      "    c = new;\n"
      "    w = new(c);\n"
      "    c.run();\n"
      "    #1 clk = 1;\n"
      "    #1 clk = 0; c = null;\n"
      "    repeat (4) begin #1 repeat (50) z = new; end\n"
      "    $display(\"%0d %0d\", v, w.get() == null);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "7 1\n");
}

TEST(ClassGcSim, AutomaticArrayAndLocalOfAStaticFunctionAreReclaimed) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C; int x = 7; endclass\n"
          "module t;\n"
          "  C z;\n"
          "  weak_reference #(C) wa, wf, wk;\n"
          "  function void f();\n"
          "    automatic C c = new;\n"
          "    wf = new(c);\n"
          "  endfunction\n"
          "  initial begin\n"
          "    automatic C c = new;\n"
          "    automatic C a [2];\n"
          "    a[1] = c;\n"
          "    wa = new(c);\n"
          "    c = null;\n"
          "  end\n"
          "  initial begin\n"
          "    static C s = new;\n"
          "    wk = new(s);\n"
          "  end\n"
          "  initial begin\n"
          "    f();\n"
          "    repeat (4) begin #1 repeat (50) z = new; end\n"
          "    $display(\"%0d %0d %0d\", wa.get() == null, wf.get() == null,\n"
          "             wk.get() == null);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassGcSim, AWaitingAssignmentKeepsNoLocalAndNoFinishedMethodsObject) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int v, w;\n"
                       "  event go;\n"
                       "  class C;\n"
                       "    task run(); w <= @(go) 6; endtask\n"
                       "  endclass\n"
                       "  C z;\n"
                       "  weak_reference #(C) wl, wm;\n"
                       "  initial begin\n"
                       "    automatic C c = new;\n"
                       "    wl = new(c);\n"
                       "    v <= @(go) 5;\n"
                       "    c = new;\n"
                       "    wm = new(c);\n"
                       "    c.run();\n"
                       "  end\n"
                       "  initial begin\n"
                       "    repeat (4) begin #1 repeat (50) z = new; end\n"
                       "    $display(\"%0d %0d %0d %0d\", wl.get() == null, "
                       "wm.get() == null, v, w);\n"
                       "    -> go;\n"
                       "    #1 $display(\"%0d %0d\", v, w);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 1 0 0\n5 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassGcSim, AnObjectAWaitingAssignmentsEventReadsIsKept) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  bit clk;\n"
          "  int a, b, c;\n"
          "  class K; bit on = 1; endclass\n"
          "  class C;\n"
          "    K kid = new;\n"
          "    function bit ready(); return kid.on; endfunction\n"
          "    task by_name(); a <= @(posedge clk iff kid.on) 1; endtask\n"
          "    task by_this(); b <= @(posedge clk iff this.kid.on) 2; endtask\n"
          "    task by_call(); c <= @(posedge clk iff ready()) 3; endtask\n"
          "  endclass\n"
          "  C z;\n"
          "  initial begin\n"
          "    automatic C o = new;\n"
          "    o.by_name();\n"
          "    o = new;\n"
          "    o.by_this();\n"
          "    o = new;\n"
          "    o.by_call();\n"
          "  end\n"
          "  initial begin\n"
          "    repeat (4) begin #1 repeat (50) z = new; end\n"
          "    clk = 1;\n"
          "    #1 $display(\"%0d %0d %0d\", a, b, c);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 2 3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassGcSim, ANamedBlocksLocalOfAnAutomaticFunctionIsReclaimed) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C; int x = 7; endclass\n"
                       "module t;\n"
                       "  C z;\n"
                       "  weak_reference #(C) w;\n"
                       "  function automatic void f();\n"
                       "    begin : b\n"
                       "      C c = new;\n"
                       "      w = new(c);\n"
                       "    end\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    f();\n"
                       "    repeat (4) begin #1 repeat (50) z = new; end\n"
                       "    $display(\"%0d\", w.get() == null);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassGcSim, AnObjectAWaitingProcessHoldsInALocalArrayIsKept) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C; int x = 7; endclass\n"
                       "module t;\n"
                       "  C z;\n"
                       "  weak_reference #(C) w;\n"
                       "  initial begin\n"
                       "    automatic C a [2];\n"
                       "    a[1] = new;\n"
                       "    w = new(a[1]);\n"
                       "    #9 $display(\"%0d %0d\", w.get() == a[1], "
                       "a[1].x);\n"
                       "  end\n"
                       "  initial repeat (5) begin #1 repeat (50) z = new; "
                       "end\n"
                       "endmodule\n",
                       f),
            "1 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassGcSim, ABuiltInReferentNothingHoldsIsCleared) {
  SimFixture f;
  std::string out = RunCapture(
      "class C; endclass\n"
      "module m;\n"
      "  C o = new, z;\n"
      "  weak_reference #(C) w1;\n"
      "  mailbox #(int) mb = new;\n"
      "  semaphore s = new;\n"
      "  weak_reference #(weak_reference #(C)) w2;\n"
      "  weak_reference #(mailbox #(int)) wm;\n"
      "  weak_reference #(semaphore) ws;\n"
      "  initial begin\n"
      "    w1 = new(o);\n"
      "    w2 = new(w1);\n"
      "    wm = new(mb);\n"
      "    ws = new(s);\n"
      "    w1 = null;\n"
      "    mb = null;\n"
      "    s = null;\n"
      "    #10 $display(\"%0d %0d %0d\", w2.get() == null, wm.get() == null, "
      "ws.get() == null);\n"
      "  end\n"
      "  initial repeat (5) begin #1 repeat (50) z = new; end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "1 1 1\n");
}

TEST(ClassGcSim, ABuiltInReferentHeldAwayFromAVariableIsNotCleared) {
  SimFixture f;
  std::string out = RunCapture(
      "class C; endclass\n"
      "class H;\n"
      "  weak_reference #(C) w;\n"
      "  mailbox #(int) mb = new;\n"
      "  semaphore s = new;\n"
      "endclass\n"
      "module m;\n"
      "  C o = new, z;\n"
      "  H h = new;\n"
      "  weak_reference #(C) t, q [$];\n"
      "  weak_reference #(weak_reference #(C)) w2, w3;\n"
      "  weak_reference #(mailbox #(int)) wm;\n"
      "  weak_reference #(semaphore) ws;\n"
      "  initial begin\n"
      "    t = new(o);\n"
      "    h.w = t;\n"
      "    w2 = new(t);\n"
      "    t = new(o);\n"
      "    q.push_back(t);\n"
      "    w3 = new(t);\n"
      "    t = null;\n"
      "    wm = new(h.mb);\n"
      "    ws = new(h.s);\n"
      "    #10 $display(\"%0d %0d %0d %0d\", w2.get() == h.w, "
      "w3.get() == q[0], wm.get() == h.mb, ws.get() == h.s);\n"
      "  end\n"
      "  initial repeat (5) begin #1 repeat (50) z = new; end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "1 1 1 1\n");
}

}  // namespace
