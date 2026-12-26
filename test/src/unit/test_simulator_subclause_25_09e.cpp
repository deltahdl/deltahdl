#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr char kNullReport[] = "reference through a null virtual interface";

constexpr char kInterface[] = R"sv(
interface leaf; int w; endinterface
interface bus;
  typedef struct { int a, b; } pair_t;
  pair_t st;
  int x, arr[4];
  logic [7:0] vec;
  logic clk = 0;
  event done;
  leaf s();
  function int f(); return x + 1; endfunction
endinterface
package pk; virtual interface bus v, many[2], list[$]; endpackage
)sv";

constexpr char kTop[] = R"sv({}module top;
  bus b(), b2();
  virtual bus v = b, w;
  {}
  initial begin
    {}
  end
endmodule
)sv";

std::string RunStatements(std::string_view declarations,
                          std::string_view statements, SimFixture& f) {
  return RunCapture(std::format(kTop, kInterface, declarations, statements), f);
}

TEST(VirtualInterfaceSim, AnObjectInAContainerHoldsTheHandle) {
  SimFixture f;
  EXPECT_EQ(RunStatements(R"sv(
  class holder; virtual bus vif; holder next; endclass
  holder one = new, da[2], dq[$], daa[string], dd[];
  int k = 1;)sv",
                          R"sv(
    one.vif = b; da[1] = one; dq.push_back(one); daa["k"] = one;
    dd = new[2]; dd[1] = one; one.next = one;
    da[1].vif.st.a = 3; dq[0].vif.x = 4; daa["k"].vif.arr[2] = 5;
    dd[k].vif.st.b <= 6; da[k].next.vif.arr[1] <= 7;
    #1 $display("%0d %0d %0d %0d %0d", b.st.a, b.x, b.arr[2], b.st.b, b.arr[1]);
    $display("%0d %0d %0d %0d %0d", dq[0].vif.st.a, daa["k"].vif.x,
             dd[k].vif.arr[2], da[1].vif.st.b, dq[k - 1].next.vif.arr[1]);)sv",
                          f),
            "3 4 5 6 7\n3 4 5 6 7\n");
}

TEST(VirtualInterfaceSim, AFunctionCallsResultIsTheHandle) {
  SimFixture f;
  EXPECT_EQ(RunStatements(R"sv(
  class holder;
    virtual bus vif;
    function virtual bus get(); return vif; endfunction
  endclass
  holder one = new;
  int calls = 0;
  function automatic virtual bus pick(bit second);
    calls++; return second ? b2 : b;
  endfunction
  function automatic holder object(); return one; endfunction)sv",
                          R"sv(
    one.vif = b2; b.x = 3; b2.x = 4; b.st.a = 5; b2.arr[1] = 6;
    $display("%0d %0d %0d %0d", pick(0).x, pick(1).x, pick(0).st.a, calls);
    $display("%0d %0d %0d", object().vif.x, one.get().x, one.get().arr[1]);)sv",
                          f),
            "3 4 5 3\n4 4 6\n");
}

TEST(VirtualInterfaceSim, ACallThatGivesTheHolderRunsOnce) {
  SimFixture f;
  EXPECT_EQ(RunStatements(R"sv(
  class holder; virtual bus vif; int n = 2, q[$] = '{7, 8}; endclass
  holder one = new;
  int calls = 0, k;
  function automatic holder object(); calls++; return one; endfunction)sv",
                          R"sv(
    one.vif = b; b.x = 3; b.arr[1] = 6;
    k = object().vif.x; $display("%0d %0d", k, calls);
    k = object().vif.arr[1] + 1; $display("%0d %0d", k, calls);
    k = object().vif.f(); $display("%0d %0d", k, calls);
    k = object().q.size(); $display("%0d %0d", k, calls);
    k = object().q[1] + object().n; $display("%0d %0d", k, calls);)sv",
                          f),
            "3 1\n7 2\n4 3\n2 4\n10 6\n");
}

TEST(VirtualInterfaceSim, APackageHoldsAContainerOfHandles) {
  SimFixture f;
  EXPECT_EQ(RunStatements("", R"sv(
    pk::many[1] = b; pk::many[1].x = 4; pk::list.push_back(b2);
    pk::list[0].st.a = 5; pk::list[0].arr[1] = 6;
    $display("%0d %0d %0d %0d", b.x, b2.st.a, b2.arr[1], pk::list.size());
    $display("%0d %0d", pk::many[1].x, pk::list[0].st.a);)sv",
                          f),
            "4 5 6 1\n4 5\n");
}

TEST(VirtualInterfaceSim, APackageHoldsTheHandle) {
  SimFixture f;
  EXPECT_EQ(RunStatements("", R"sv(
    pk::v = b; pk::v.x = 4; pk::v.st.a <= 5; pk::v.arr[1] = 6;
    #1 $display("%0d %0d %0d", b.x, b.st.a, b.arr[1]);
    $display("%0d %0d %0d", pk::v.x, pk::v.st.a, pk::v.arr[1]);)sv",
                          f),
            "4 5 6\n4 5 6\n");
}

TEST(VirtualInterfaceSim, AHandleOfAnotherInstanceIsReached) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::format(R"sv({}
module child;
  virtual bus held, many[2];
endmodule
module top;
  bus b(), b2();
  child u();
  initial begin
    u.held = b; u.many[1] = b2;
    u.held.x = 3; u.held.st.a = 4; top.u.many[1].arr[2] = 5;
    $display("%0d %0d %0d", b.x, b.st.a, b2.arr[2]);
    $display("%0d %0d %0d", u.held.x, top.u.held.st.a, u.many[1].arr[2]);
  end
endmodule
)sv",
                                   kInterface),
                       f),
            "3 4 5\n3 4 5\n");
}

TEST(VirtualInterfaceSim, AReferenceFormalIsTheHandleOfItsElement) {
  SimFixture f;
  EXPECT_EQ(RunStatements(R"sv(
  virtual bus vq[$], va[2], vm[string];
  function automatic int total(ref virtual bus h);
    h.arr[1] += 1; return h.st.a + h.arr[1];
  endfunction)sv",
                          R"sv(
    b.st.a = 3; b2.st.a = 40;
    vq.push_back(b); va[1] = b2; vm["k"] = b;
    $display("%0d", total(vq[0])); $display("%0d", total(va[1]));
    $display("%0d", total(vm["k"])); $display("%0d", total(v));)sv",
                          f),
            "4\n41\n5\n6\n");
}

TEST(VirtualInterfaceSim, AnArrayPassedByValueHoldsTheHandles) {
  SimFixture f;
  EXPECT_EQ(RunStatements(R"sv(
  typedef virtual bus bus_t;
  typedef virtual bus two_t[2];
  virtual bus va[2], vm[2][3], vq[$], vd[], vk[string];
  bus_t vt[2];
  function automatic int fixed(virtual bus h[2]);
    h[1].arr[1]++; return h[1].st.a * 10 + h[1].x;
  endfunction
  function automatic int down(virtual bus h[1:0]); return h[0].x; endfunction
  function automatic int named(bus_t h[2]); return h[1].st.a; endfunction
  function automatic int whole(two_t h); return h[1].st.a; endfunction
  function automatic int rows(virtual bus h[2][3]);
    return h[1][2].st.a;
  endfunction
  function automatic int queue(virtual bus h[$]);
    return h[1].st.a * 10 + h.size();
  endfunction
  function automatic int dynamic(virtual bus h[]);
    return h[1].st.a * 10 + h.size();
  endfunction
  function automatic int keyed(virtual bus h[string]);
    return h["k"].st.a * 10 + h.num();
  endfunction
  function int kept(virtual bus h[2]); return h[1].st.a; endfunction)sv",
                          R"sv(
    b.x = 1; b2.x = 5; b2.st.a = 4;
    va = '{b, b2}; vt = '{b, b2}; vq = '{b, b2}; vd = '{b, b2};
    foreach (vm[i, j]) vm[i][j] = b2;
    vk["k"] = b2;
    $display("%0d %0d %0d", fixed(va), fixed(vq), b2.arr[1]);
    $display("%0d %0d %0d", down(va), named(vt), whole(va));
    $display("%0d %0d %0d", rows(vm), queue(vq), dynamic(vd));
    $display("%0d %0d %0d", keyed(vk), kept(va), kept('{b2, b}));)sv",
                          f),
            "45 45 2\n5 4 4\n4 42 42\n41 4 0\n");
}

TEST(VirtualInterfaceSim, AnArrayPassedOutHoldsTheHandles) {
  SimFixture f;
  EXPECT_EQ(RunStatements(R"sv(
  virtual bus va[2], vq[$];
  function automatic void give(output virtual bus h[2]);
    h = '{b, b2}; h[1].st.a = 6;
  endfunction
  function automatic void swap(inout virtual bus h[2]);
    h[0].st.b = 7; h = '{h[1], h[0]}; h[0].st.b = 8;
  endfunction
  function automatic void grow(inout virtual bus h[$]);
    h.push_back(b2); h[0].arr[0] = 9;
  endfunction
  task automatic drive(virtual bus h[2]);
    h[0].st.a <= 3; #1 h[1].arr[3] = h[0].st.a;
  endtask)sv",
                          R"sv(
    give(va); $display("%0d %0d", b2.st.a, va[1].st.a);
    swap(va); $display("%0d %0d %0d", b.st.b, b2.st.b, va[0].st.a);
    grow(vq); $display("%0d %0d", b2.arr[0], vq[0].arr[0]);
    drive(va); $display("%0d %0d", b2.st.a, b.arr[3]);)sv",
                          f),
            "6 6\n7 8 6\n9 9\n3 3\n");
}

TEST(VirtualInterfaceSim, AMethodsArrayFormalHoldsTheHandles) {
  SimFixture f;
  EXPECT_EQ(RunStatements(R"sv(
  typedef virtual bus bus_t;
  class holder;
    int n = 1;
    function int fixed(virtual bus h[2]); return h[n].st.a; endfunction
    function int queue(bus_t h[$]); return h[n].st.a; endfunction
    static function int keyed(bus_t h[int]); return h[7].st.a; endfunction
  endclass
  holder c = new;
  virtual bus va[2], vq[$], vk[int];)sv",
                          R"sv(
    b2.st.a = 4; va = '{b, b2}; vq = '{b, b2}; vk[7] = b2;
    $display("%0d %0d %0d", c.fixed(va), c.queue(vq), holder::keyed(vk));)sv",
                          f),
            "4 4 4\n");
}

TEST(VirtualInterfaceSim, AClassPropertyIsAContainerOfHandles) {
  SimFixture f;
  EXPECT_EQ(RunStatements(R"sv(
  class holder;
    virtual bus vq[$], vd[], va[string];
    static virtual bus shared[$];
    function void add(virtual bus h);
      vq.push_back(h); this.vq.push_back(h); shared.push_back(h);
    endfunction
    function int count(); return vq.size() * 10 + this.vq.size(); endfunction
    static function int kept(); return shared.size(); endfunction
  endclass
  holder c = new;)sv",
                          R"sv(
    c.vq.push_back(b2); $display("%0d", c.vq.size());
    c.add(b); $display("%0d %0d %0d", c.count(), holder::kept(),
                       holder::shared.size());
    c.vd = new[3]; $display("%0d", c.vd.size());
    c.va["k"] = b; $display("%0d %0d %0d", c.va.num(), c.va.exists("k"),
                            c.va.exists("n"));
    c.vq[0].st.a = 4; c.vq[1].st.a = 5; c.vd[2] = b2; c.vd[2].arr[1] = 6;
    c.va["k"].arr[2] = 7; holder::shared[0].arr[3] = 8;
    $display("%0d %0d %0d %0d %0d", b2.st.a, b.st.a, b2.arr[1], b.arr[2],
             b.arr[3]);
    c.vd.delete(); $display("%0d", c.vd.size());)sv",
                          f),
            "1\n33 1 1\n3\n1 1 0\n4 5 6 7 8\n0\n");
}

TEST(VirtualInterfaceSim, AMethodsContainerIsNotTheModulesOfItsName) {
  SimFixture f;
  EXPECT_EQ(RunStatements(R"sv(
  virtual bus vq[$], vif;
  class holder;
    virtual bus vq[$], vif;
    function int count(virtual bus h);
      vif = h; vif.st.a = 6; return vq.size();
    endfunction
    function int first(); return vq[0].st.a; endfunction
  endclass
  holder c = new;)sv",
                          R"sv(
    vif = b; vq.push_back(b); c.vq.push_back(b2); c.vq.push_back(b);
    $display("%0d %0d %0d", c.count(b2), c.first(), vq.size());
    $display("%0d %0d", b.st.a, b2.st.a);)sv",
                          f),
            "2 6 1\n0 6\n");
}

TEST(VirtualInterfaceSim, APoppedElementIsTheHandle) {
  SimFixture f;
  EXPECT_EQ(RunStatements(R"sv(
  class holder; virtual bus vq[$]; endclass
  holder c = new;
  virtual bus vq[$];)sv",
                          R"sv(
    b.x = 3; b2.x = 4; b2.st.a = 5;
    c.vq.push_back(b); c.vq.push_back(b2); vq.push_back(b2);
    $display("%0d", c.vq.pop_front().x); $display("%0d", c.vq.size());
    $display("%0d", c.vq.pop_back().st.a); $display("%0d", c.vq.size());
    $display("%0d", vq.pop_front().st.a); $display("%0d", vq.size());)sv",
                          f),
            "3\n1\n5\n0\n5\n0\n");
}

TEST(VirtualInterfaceSim, AnElementsIndexIsEvaluatedOnce) {
  SimFixture f;
  EXPECT_EQ(RunStatements(R"sv(
  virtual bus va[8];
  int i = 0, k;)sv",
                          R"sv(
    foreach (va[n]) va[n] = b;
    va[i++].x = 4; $display("%0d %0d", i, b.x);
    va[i++].st.a += 3; $display("%0d %0d", i, b.st.a);
    va[i++].arr[1]++; $display("%0d %0d", i, b.arr[1]);
    va[i++].arr[2] <= 9; #1 $display("%0d %0d", i, b.arr[2]);
    k = va[i++].x + 1; $display("%0d %0d", i, k);)sv",
                          f),
            "1 4\n2 3\n3 1\n4 9\n5 5\n");
}

TEST(VirtualInterfaceSim, AMethodReachesTheHandlesOfItsObject) {
  SimFixture f;
  EXPECT_EQ(RunStatements(R"sv(
  class base;
    virtual bus vif;
    static virtual bus shared;
    virtual bus arr[2];
  endclass
  class derived extends base;
    task run();
      vif.st.a = 1; this.vif.st.b = 2; super.vif.arr[0] = 3;
      shared.arr[1] = 4; derived::shared.arr[2] = 5; arr[1].arr[3] <= 6;
    endtask
    function int sum();
      return vif.st.a * this.vif.st.b + super.vif.arr[0] * shared.arr[1] +
             base::shared.arr[2] * arr[1].arr[3];
    endfunction
  endclass
  derived d = new;)sv",
                          R"sv(
    d.vif = b; derived::shared = b; d.arr[1] = b; d.run();
    #1 $display("%0d %0d %0d %0d %0d %0d", b.st.a, b.st.b, b.arr[0], b.arr[1],
                b.arr[2], b.arr[3]);
    $display("%0d", d.sum());)sv",
                          f),
            "1 2 3 4 5 6\n44\n");
}

TEST(VirtualInterfaceSim, AStructureHoldsTheHandle) {
  SimFixture f;
  EXPECT_EQ(RunStatements(R"sv(
  typedef struct { virtual bus h; int n; } slot_t;
  slot_t one, many[2];
  int k = 1;)sv",
                          R"sv(
    one.h = b; many[1].h = b2;
    one.h.st.a = 3; many[k].h.arr[2] = 4; one.h.arr[1] <= 5;
    #1 $display("%0d %0d %0d", b.st.a, b2.arr[2], b.arr[1]);
    $display("%0d %0d", one.h.st.a, many[1].h.arr[2]);)sv",
                          f),
            "3 4 5\n3 4\n");
}

TEST(VirtualInterfaceSim, ARunningMethodsNamesStayItsOwnBesideTheHandle) {
  SimFixture f;
  EXPECT_EQ(
      RunStatements(R"sv(
  class user;
    int x = 2, st = 1;
    task run(virtual bus h);
      int arr = 3;
      h.arr[x] = 7; h.arr[arr] = x + st; h.st.a = h.arr[x] + x;
      $display("%0d %0d %0d", h.arr[2], h.arr[3], h.st.a);
    endtask
  endclass
  user u = new;)sv",
                    "u.run(b2); $display(\"%0d %0d\", b2.arr[2], b.x);", f),
      "7 3 9\n7 0\n");
}

TEST(VirtualInterfaceSim, ATimedTargetIsFoundAfterTheWait) {
  SimFixture f;
  EXPECT_EQ(RunStatements("", R"sv(
    fork
      v.st.a = #2 5;
      #1 v = b2;
    join
    $display("%0d %0d", b.st.a, b2.st.a);
    fork
      v.arr[1] = @(posedge b.clk) 6;
      begin #1 v = b; #1 b.clk = 1; end
    join
    $display("%0d %0d", b.arr[1], b2.arr[1]);)sv",
                          f),
            "0 5\n6 0\n");
}

TEST(VirtualInterfaceSim, ANonblockingTargetIsFoundWhereItIsWritten) {
  SimFixture f;
  EXPECT_EQ(RunStatements("", R"sv(
    v.st.a <= #2 5; v.arr[1] <= 6; v = b2;
    #3 $display("%0d %0d %0d %0d", b.st.a, b2.st.a, b.arr[1], b2.arr[1]);)sv",
                          f),
            "5 0 6 0\n");
}

TEST(VirtualInterfaceSim, ASkippedOperandOfANullHandleIsNotReported) {
  SimFixture f;
  EXPECT_EQ(RunStatements("int k;", R"sv(
    if (w != null && w.st.a == 3) $display("and");
    if (w == null || w.x) $display("or");
    if ((w != null) -> w.arr[1]) $display("implies");
    k = w == null ? 4 : w.st.a; $display("%0d", k);
    k = w != null ? w.x : 5; $display("%0d", k);
    k = w == null ? 6 : w.f() + 1; $display("%0d", k);
    case (1) w == null: $display("first"); w.x: $display("item"); endcase)sv",
                          f),
            "or\nimplies\n4\n5\n6\nfirst\n");
}

TEST(VirtualInterfaceSim, ASkippedOperandCallsNoFunction) {
  SimFixture f;
  EXPECT_EQ(RunStatements(R"sv(
  int calls = 0, k;
  function automatic virtual bus pick(); calls++; return b; endfunction)sv",
                          R"sv(
    b.x = 1; b.st.a = 2;
    k = 0 && pick().x; $display("%0d %0d", k, calls);
    k = 1 || pick().st.a; $display("%0d %0d", k, calls);
    k = 1 ? 7 : pick().x; $display("%0d %0d", k, calls);
    k = 1 && pick().x; $display("%0d %0d", k, calls);
    k = 0 ? 7 : pick().st.a; $display("%0d %0d", k, calls);
    k = 0 -> pick().x; $display("%0d %0d", k, calls);)sv",
                          f),
            "0 0\n1 0\n7 0\n1 1\n2 2\n1 2\n");
}

TEST(VirtualInterfaceSim, AnOperandNotSkippedReachesItsComponent) {
  SimFixture f;
  EXPECT_EQ(RunStatements("logic [3:0] n; logic [7:0] y;", R"sv(
    v.st.a = 3; v.arr[1] = 1; v.vec = 8'hf0; n = 4'hf;
    $display("%0d %0d", v != null && v.st.a == 3, v == null || v.arr[1]);
    $display("%0d %0d", 1 -> v.arr[0], 1 -> v.arr[1]);
    y = v != null ? n + 1 : v.vec; $display("%h", y);
    y = v == null ? n : v.vec; $display("%h", y);
    case (3) v.arr[1]: $display("one"); v.st.a: $display("three"); endcase)sv",
                          f),
            "1 1\n0 1\n10\nf0\nthree\n");
}

void ExpectNullReference(std::string_view declarations,
                         std::string_view statement) {
  SCOPED_TRACE(statement);
  SimFixture f;
  const std::string kSource =
      std::format(kTop, kInterface, declarations,
                  std::format("$display(\"before\");\n    {}\n    "
                              "$display(\"after\");",
                              statement));
  EXPECT_EQ(RunCapture(kSource, f), "before\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kNullReport,
                            LineHolding(kSource, statement), "25.9"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(VirtualInterfaceSim, EveryUseOfANullHandleIsOneFatalError) {
  for (std::string_view statement : {"w.st.a = 1;",
                                     "w.st.a <= 1;",
                                     "w.arr[1] = 1;",
                                     "w.arr[1]++;",
                                     "w.st.a += 1;",
                                     "k = w.st.a;",
                                     "k = w.arr[1] + w.st.b;",
                                     "k = 1 && w.st.a;",
                                     "k = 0 || w.x;",
                                     "k = 1 ? w.st.a : 2;",
                                     "k = 0 ? 2 : w.st.a;",
                                     "if (w.st.a) k = 1;",
                                     "k = w.s.w;",
                                     "$display(\"%0d\", w.st.a);",
                                     "k = {w.x, w.vec};",
                                     "k = va[1].st.a;",
                                     "k = none().x;",
                                     "k = none().st.a;",
                                     "k = w.f();",
                                     "k = 1 + w.f();",
                                     "k = 1 && w.f();",
                                     "foreach (w.arr[n]) k = n;",
                                     "wait (w.st.a);",
                                     "@(w.st.a);",
                                     "w.st.a = #1 2;",
                                     "-> w.done;",
                                     "case (w.st.a) 1: k = 1; endcase"}) {
    ExpectNullReference(
        "int k; virtual bus va[2];\n"
        "  function automatic virtual bus none(); return null; endfunction",
        statement);
  }
}

constexpr char kEvents[] = R"sv(
interface alarm;
  event e, last, ea[2], em[2][2], ed[];
  modport listed(ref e);
endinterface
package pa; virtual alarm v; endpackage
module top;
  alarm i(), j();
  virtual alarm v = i, va[2];
  virtual alarm.listed m = i;
  class holder; virtual alarm vif; task fire(); -> vif.e; endtask endclass
  holder c = new;
  task automatic fire(virtual alarm h); -> h.e; endtask
  task automatic wait_for(event w, output time at); @(w) at = $time; endtask
  {}
endmodule
)sv";

TEST(VirtualInterfaceSim, AnEventIsTriggeredThroughEveryHandle) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::format(kEvents, R"sv(
  int by_instance = 0, by_handle = 0;
  initial forever @(i.e) by_instance++;
  initial forever @(v.e) by_handle++;
  initial begin
    c.vif = i; va[1] = i;
    #1 -> v.e; #1 $display("%0d %0d", by_instance, by_handle);
    ->> v.e; #1 $display("%0d %0d", by_instance, by_handle);
    c.fire(); #1 $display("%0d %0d", by_instance, by_handle);
    -> c.vif.e; #1 $display("%0d %0d", by_instance, by_handle);
    fire(i); #1 $display("%0d %0d", by_instance, by_handle);
    -> va[1].e; #1 $display("%0d %0d", by_instance, by_handle);
    -> m.e; $display("%0d %0d", v.e.triggered, j.e.triggered);
    #1 $display("%0d %0d", by_instance, by_handle);
    v = j; -> v.e; $display("%0d %0d", i.e.triggered, j.e.triggered);
    #1 $display("%0d", by_instance);
  end)sv"),
                       f),
            "1 1\n2 2\n3 3\n4 4\n5 5\n6 6\n1 0\n7 7\n0 1\n7\n");
}

TEST(VirtualInterfaceSim, AnEventIsAwaitedThroughEveryHandle) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::format(kEvents, R"sv(
  time at_element, at_row, at_dynamic, at_property, at_array, at_package;
  time at_argument, at_order;
  initial begin
    i.ed = new[2]; c.vif = i; va[1] = i; pa::v = i;
    fork
      @(v.ea[1]) at_element = $time;
      @(v.em[1][0]) at_row = $time;
      @(v.ed[1]) at_dynamic = $time;
      @(c.vif.e) at_property = $time;
      @(va[1].last) at_array = $time;
      @(pa::v.last) at_package = $time;
      wait_for(v.e, at_argument);
      wait_order (v.e, v.last) at_order = $time;
      begin
        #1 -> v.ea[1]; #1 -> v.em[1][0]; #1 -> v.ed[1]; #1 -> i.e; #1 -> i.last;
      end
    join
    $display("%0d %0d %0d", at_element, at_row, at_dynamic);
    $display("%0d %0d %0d", at_property, at_array, at_package);
    $display("%0d %0d", at_argument, at_order);
  end)sv"),
                       f),
            "1 2 3\n4 5 5\n4 5\n");
}

TEST(VirtualInterfaceSim, ANestedInstanceIsAVirtualInterfacesValue) {
  SimFixture f;
  EXPECT_EQ(RunStatements("virtual leaf l;", R"sv(
    b.s.w = 3; b2.s.w = 4;
    l = v.s; $display("%0d %0d %0d", l.w, l == v.s, l == b2.s);
    v = b2; l = v.s; $display("%0d", l.w);)sv",
                          f),
            "3 1 0\n4\n");
}

TEST(VirtualInterfaceSim, ALoopFollowsAHandleThatChanges) {
  SimFixture f;
  EXPECT_EQ(RunStatements("virtual bus va[2]; int sum = 0;", R"sv(
    va[0] = b; va[1] = b2; b.st.a = 3; b2.st.a = 40;
    foreach (va[n]) begin v = va[n]; v.arr[n] = v.st.a; sum += v.arr[n]; end
    for (int n = 0; n < 2; n++) sum += va[n].st.a * 100;
    $display("%0d %0d %0d", b.arr[0], b2.arr[1], sum);)sv",
                          f),
            "3 40 4343\n");
}

TEST(VirtualInterfaceSim, TwoHandlesInOneExpressionStayApart) {
  SimFixture f;
  EXPECT_EQ(RunStatements("", R"sv(
    w = b2; v.st.a = 3; w.st.a = 40; v.arr[1] = 5; w.arr[1] = 60;
    $display("%0d", v.st.a + w.st.a * 10 + v.arr[1] * 1000);
    {v.st.b, w.st.b} = {32'd7, 32'd8}; $display("%0d %0d", b.st.b, b2.st.b);
    v.arr[w.st.a - 38] = w.arr[v.st.a - 2]; $display("%0d", b.arr[2]);)sv",
                          f),
            "5403\n7 8\n60\n");
}

constexpr char kScopes[] = R"sv(
interface link(input logic clk);
  int d, n;
  task add(int by); d += by; endtask
  function int twice(); return 2 * d; endfunction
  clocking cb @(posedge clk); input i = d; output o = n; endclocking
endinterface
package pc;
  typedef virtual link link_t;
  virtual link v, never, two[2], some[], list[$], by_name[string];
  link_t named;
endpackage
virtual link in_unit;
module top;
  {}
  logic clk = 0;
  link a(clk), b(clk);
  initial begin
    {}
  end
endmodule
)sv";

struct NameInAScope {
  std::string_view imported;
  std::string_view name;
};

constexpr NameInAScope kNamesInScopes[] = {
    {.imported = "", .name = "pc::v"},
    {.imported = "import pc::*;", .name = "v"},
    {.imported = "import pc::v;", .name = "v"},
    {.imported = "", .name = "in_unit"},
    {.imported = "", .name = "$unit::in_unit"},
};

TEST(VirtualInterfaceSim, OneOfAPackageOrTheUnitReachesItsInstance) {
  for (const NameInAScope& scoped : kNamesInScopes) {
    SCOPED_TRACE(std::format("{} {}", scoped.imported, scoped.name));
    const std::string kStatements = std::format(R"sv(
    $display("%0d", {0} == null);
    {0} = a; a.d = 5; $display("%0d", {0}.d);
    {0}.d = 6; $display("%0d", a.d);
    {0}.d <= 7; #1 $display("%0d", a.d);
    $display("%0d %0d %0d", {0} == null, {0} == a, {0} == b);
    {0}.add(3); $display("%0d %0d", a.d, {0}.twice());)sv",
                                                scoped.name);
    SimFixture f;
    EXPECT_EQ(RunCapture(std::format(kScopes, scoped.imported, kStatements), f),
              "1\n5\n6\n7\n0 1 0\n10 20\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(VirtualInterfaceSim, OneOfAPackageOrTheUnitIsWaitedOnAndDriven) {
  for (const NameInAScope& scoped : kNamesInScopes) {
    SCOPED_TRACE(std::format("{} {}", scoped.imported, scoped.name));
    const std::string kStatements = std::format(R"sv(
    {0} = a; a.d = 5;
    fork
      @(posedge {0}.clk) $display("edge %0t", $time);
      @({0}.cb) $display("block %0t %0d", $time, {0}.cb.i);
      #1 clk = 1;
    join
    {0}.cb.o <= 31;
    #1 clk = 0; #1 clk = 1; #1 $display("%0d", a.n);)sv",
                                                scoped.name);
    SimFixture f;
    EXPECT_EQ(RunCapture(std::format(kScopes, scoped.imported, kStatements), f),
              "edge 1\nblock 1 5\n31\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(VirtualInterfaceSim, AContainerAndATypedefOfAPackageHoldTheHandle) {
  for (std::string_view imported : {"", "import pc::*;"}) {
    SCOPED_TRACE(imported);
    const std::string_view kScope = imported.empty() ? "pc::" : "";
    const std::string kStatements = std::format(R"sv(
    a.d = 5;
    {0}two[1] = a; {0}two[1].d++; $display("%0d", {0}two[1].d);
    {0}some = new[2]; {0}some[1] = a; {0}some[1].d++;
    $display("%0d", {0}some[1].d);
    {0}list.push_back(a); {0}list[0].d++; $display("%0d", {0}list[0].d);
    {0}by_name["k"] = a; {0}by_name["k"].d++;
    $display("%0d", {0}by_name["k"].d);
    {0}named = a; {0}named.d++; $display("%0d %0d", {0}named.d, a.d);)sv",
                                                kScope);
    SimFixture f;
    EXPECT_EQ(RunCapture(std::format(kScopes, imported, kStatements), f),
              "6\n7\n8\n9\n10 10\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(VirtualInterfaceSim, OneOfAPackageOrTheUnitThatIsNullIsAFatalError) {
  for (std::string_view name : {"pc::never", "in_unit"}) {
    SCOPED_TRACE(name);
    const std::string kDesign = std::format(
        kScopes, "",
        std::format("$display(\"before\"); a.d = {}.d;\n    $display(\"on\");",
                    name));
    SimFixture f;
    EXPECT_EQ(RunCapture(kDesign, f), "before\n");
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kNullReport,
                              LineHolding(kDesign, "before"), "25.9"));
    EXPECT_EQ(f.diag.ErrorCount(), 1u);
  }
}

}  // namespace
