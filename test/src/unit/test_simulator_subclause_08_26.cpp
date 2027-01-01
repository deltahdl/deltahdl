#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

void ExpectOutput(const std::string& source, const std::string& output) {
  SimFixture f;
  EXPECT_EQ(RunCapture(source, f), output);
  EXPECT_FALSE(f.has_errors);
}

TEST(InterfaceClassSim, FifoAndStackOverAQueuePropertyThroughInterfaceHandles) {
  EXPECT_EQ(RunAndGet("interface class PutImp#(type PUT_T = logic);\n"
                      "  pure virtual function void put(PUT_T a);\n"
                      "endclass\n"
                      "interface class GetImp#(type GET_T = logic);\n"
                      "  pure virtual function GET_T get();\n"
                      "endclass\n"
                      "class Fifo#(type T = logic, int DEPTH = 1)\n"
                      "    implements PutImp#(T), GetImp#(T);\n"
                      "  T myFifo[$:DEPTH-1];\n"
                      "  virtual function void put(T a);\n"
                      "    myFifo.push_back(a);\n"
                      "  endfunction\n"
                      "  virtual function T get();\n"
                      "    get = myFifo.pop_front();\n"
                      "  endfunction\n"
                      "endclass\n"
                      "class Stack#(type T = logic, int DEPTH = 1)\n"
                      "    implements PutImp#(T), GetImp#(T);\n"
                      "  T myFifo[$:DEPTH-1];\n"
                      "  virtual function void put(T a);\n"
                      "    myFifo.push_front(a);\n"
                      "  endfunction\n"
                      "  virtual function T get();\n"
                      "    get = myFifo.pop_front();\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int out;\n"
                      "  initial begin\n"
                      "    static Fifo#(int, 4) f = new;\n"
                      "    static Stack#(int, 4) s = new;\n"
                      "    PutImp#(int) pf, ps;\n"
                      "    GetImp#(int) gf;\n"
                      "    pf = f;\n"
                      "    ps = s;\n"
                      "    pf.put(5);\n"
                      "    pf.put(6);\n"
                      "    ps.put(5);\n"
                      "    ps.put(6);\n"
                      "    out = f.get() * 100 + s.get() * 10;\n"
                      "    gf = f;\n"
                      "    out = out + gf.get();\n"
                      "  end\n"
                      "endmodule\n",
                      "out"),
            566u);
}

TEST(InterfaceClassSim, ImplementationIsImplicitOrInheritedFromAVirtualMethod) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "interface class A; pure virtual function int fa(); endclass\n"
      "class Base implements A; virtual function int fa(); return 1; "
      "endfunction endclass\n"
      "class Sub extends Base; endclass\n"
      "class BaseV; virtual function int fa(); return 6; endfunction endclass\n"
      "class InhV extends BaseV implements A; endclass\n"
      "class BaseNV; function int fa(); return 7; endfunction endclass\n"
      "class InhNVFix extends BaseNV implements A; virtual function int fa(); "
      "return 8; endfunction endclass\n"
      "module m;\n"
      "  A ah;\n"
      "  Sub s;\n"
      "  InhV iv;\n"
      "  InhNVFix nf;\n"
      "  int r1, r2, r3, r4;\n"
      "  initial begin\n"
      "    s = new; iv = new; nf = new;\n"
      "    ah = s; r1 = ah.fa();\n"
      "    ah = iv; r2 = ah.fa();\n"
      "    ah = nf; r3 = ah.fa();\n"
      "    r4 = $cast(ah, s);\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 1u}, {"r2", 6u}, {"r3", 8u}, {"r4", 1u}});
}

TEST(InterfaceClassSim, DISABLED_AnInterfaceClassIsNamedThroughTheUnit) {
  ExpectOutput(R"(interface class I;
  pure virtual function int f(); endclass
module top;
  class D implements $unit::I;
    virtual function int f(); return 5; endfunction endclass
  D d;
  initial begin d = new; $display("%0d", d.f()); end
endmodule
)",
               "5\n");
  ExpectOutput(R"(interface class I;
  pure virtual function int f(); endclass
module top;
  interface class J extends $unit::I; endclass
  class D implements J;
    virtual function int f(); return 5; endfunction endclass
  D d;
  initial begin d = new; $display("%0d", d.f()); end
endmodule
)",
               "5\n");
}

TEST(InterfaceClassSim, DISABLED_AClassImplementsAnInterfaceClassOfAPackage) {
  ExpectOutput(R"(package pk;
  interface class I;
    pure virtual function int f(); endclass
endpackage
module top;
  class D implements pk::I;
    virtual function int f(); return 5; endfunction endclass
  D d;
  initial begin d = new; $display("%0d", d.f()); end
endmodule
)",
               "5\n");
  ExpectOutput(R"(package pk;
  interface class I;
    pure virtual function int f(); endclass
endpackage
module top; import pk::*;
  class D implements I;
    virtual function int f(); return 5; endfunction endclass
  D d;
  initial begin d = new; $display("%0d", d.f()); end
endmodule
)",
               "5\n");
  ExpectOutput(R"(package pk;
  interface class I;
    pure virtual function int f(); endclass
endpackage
module top; import pk::I;
  class D implements I;
    virtual function int f(); return 5; endfunction endclass
  D d;
  initial begin d = new; $display("%0d", d.f()); end
endmodule
)",
               "5\n");
  ExpectOutput(R"(package pk;
  interface class I;
    pure virtual function int f(); endclass
endpackage
class D implements pk::I;
  virtual function int f(); return 5; endfunction endclass
module top; D d;
  initial begin d = new; $display("%0d", d.f()); end
endmodule
)",
               "5\n");
  ExpectOutput(R"(package pk;
  interface class I;
    pure virtual function int f(); endclass
endpackage
package q;
  class D implements pk::I;
    virtual function int f(); return 5; endfunction endclass
endpackage
module top; import q::*; D d;
  initial begin d = new; $display("%0d", d.f()); end
endmodule
)",
               "5\n");
}

TEST(InterfaceClassSim, DISABLED_AnInterfaceClassExtendsOneOfAPackage) {
  ExpectOutput(R"(package pk;
  interface class I;
    pure virtual function int f(); endclass
endpackage
module top;
  interface class J extends pk::I; endclass
  class D implements J;
    virtual function int f(); return 5; endfunction endclass
  D d;
  initial begin d = new; $display("%0d", d.f()); end
endmodule
)",
               "5\n");
}

}  // namespace
