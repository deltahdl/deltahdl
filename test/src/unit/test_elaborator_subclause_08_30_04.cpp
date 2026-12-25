#include <gtest/gtest.h>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(ClassConstraintElaboration, WeakRefClearCallOk) {
  EXPECT_TRUE(
      ElabOk("class obj;\n"
             "  int x;\n"
             "endclass\n"
             "module m;\n"
             "  initial begin\n"
             "    obj strong_obj;\n"
             "    weak_reference #(obj) wr;\n"
             "    strong_obj = new();\n"
             "    wr = new(strong_obj);\n"
             "    wr.clear();\n"
             "  end\n"
             "endmodule\n"));
}

TEST(ClassConstraintElaboration, WeakRefClearUsedAsAValueIsReported) {
  {
    ElabFixture f;
    ElaborateSrc(
        "class B; int x = 7; endclass\n"
        "class D extends B; endclass\n"
        "module m;\n"
        "  B b;\n"
        "  D d, z;\n"
        "  weak_reference #(B) w;\n"
        "  int i;\n"
        "  longint k;\n"
        "  initial begin\n"
        "    b = new;\n"
        "    w = new(b);\n"
        "    i = w.clear();\n"
        "    if (w.clear()) ;\n"
        "    b = w.get();\n"
        "    void'($cast(z, w.get()));\n"
        "    w.clear();\n"
        "    k = weak_reference #(B)::get_id(d);\n"
        "  end\n"
        "endmodule\n",
        f);
    const auto& diags = f.diag.Diagnostics();
    for (const int kLine : {12, 13}) {
      EXPECT_TRUE(ReportedError(
          diags, "void function 'clear' used as expression operand", kLine,
          "13.4.1"))
          << kLine;
    }
    for (const int kLine : {16}) {
      EXPECT_FALSE(ErrorOnLine(diags, kLine)) << kLine;
    }
  }
  {
    ElabFixture f;
    ElaborateSrc(
        "class B; int x = 7; endclass\n"
        "class D extends B; endclass\n"
        "class K;\n"
        "  function void f(B b, D d);\n"
        "    weak_reference #(B) w;\n"
        "    int i;\n"
        "    longint k;\n"
        "    i = w.clear();\n"
        "    w = new(d);\n"
        "    b = w.get();\n"
        "    w.clear();\n"
        "    k = weak_reference #(B)::get_id(d);\n"
        "  endfunction\n"
        "endclass\n"
        "package pk;\n"
        "  class PB; endclass\n"
        "  function void g(PB b);\n"
        "    weak_reference #(PB) w;\n"
        "    int i;\n"
        "    longint k;\n"
        "    i = w.clear();\n"
        "    w = new(b);\n"
        "    b = w.get();\n"
        "    w.clear();\n"
        "    k = weak_reference #(PB)::get_id(b);\n"
        "  endfunction\n"
        "endpackage\n"
        "module m;\n"
        "endmodule\n",
        f);
    const auto& diags = f.diag.Diagnostics();
    for (const int kLine : {8, 21}) {
      EXPECT_TRUE(ReportedError(
          diags, "void function 'clear' used as expression operand", kLine,
          "13.4.1"))
          << kLine;
    }
    for (const int kLine : {11, 24}) {
      EXPECT_FALSE(ErrorOnLine(diags, kLine)) << kLine;
    }
  }
}

}  // namespace
