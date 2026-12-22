#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "elaborator/rtlir.h"
#include "helpers_held_library.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr std::string_view kLeaf =
    "module leaf(input logic a);\n"
    "endmodule\n";
constexpr std::string_view kTop =
    "module top;\n"
    "  leaf l(.a(1'b0));\n"
    "endmodule\n";

bool BindsTheLeaf(HeldBind& h) {
  const RtlirDesign* design = h.binder.Bind({"top"});
  EXPECT_FALSE(h.diag.HasErrors());
  if (design == nullptr || design->top_modules.size() != 1) return false;
  const RtlirModule* top = design->top_modules[0];
  return top->children.size() == 1 && top->children[0].resolved != nullptr &&
         top->children[0].resolved->name == "leaf";
}

TEST(ExternInALibrary, ACellDeclaredAgainAfterItIsCompiledStillBinds) {
  HeldLibrary held;
  held.Hold(kLeaf, "rtlLib");
  held.Hold("extern module leaf(input logic a);\n" + std::string(kTop),
            "rtlLib");
  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  EXPECT_TRUE(BindsTheLeaf(h));
}

TEST(ExternInALibrary, TheLaterDeclarationIsTheOneComparedWithTheModule) {
  HeldLibrary held;
  held.Hold("extern module leaf(input logic b);\n", "rtlLib");
  held.Hold("extern module leaf(input logic a);\n", "rtlLib");
  held.Hold(kLeaf, "rtlLib");
  held.Hold(kTop, "rtlLib");
  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  EXPECT_TRUE(BindsTheLeaf(h));
}

TEST(ExternInALibrary, ADeclarationCompiledBeforeTheModuleIsComparedWithIt) {
  HeldLibrary held;
  held.Hold("extern module leaf(input logic b);\n", "rtlLib");
  held.Hold("\n\n" + std::string(kLeaf), "rtlLib");
  held.Hold(kTop, "rtlLib");
  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  h.binder.Bind({"top"});
  EXPECT_TRUE(ReportedError(h.diag.Diagnostics(),
                            "module 'leaf' port 'a' at position 0 does not "
                            "match extern declaration port 'b'",
                            3, "23.5"));
}

void ExpectNotPrecompiled(std::string_view source, std::string_view cell,
                          uint32_t line) {
  HeldLibrary held;
  held.Hold(source, "rtlLib");
  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  EXPECT_EQ(h.binder.Bind({"top"}), nullptr);
  EXPECT_TRUE(ReportedError(
      h.diag.Diagnostics(),
      "cell '" + std::string(cell) + "' was not precompiled", line, "33.5.3"));
}

TEST(ExternInALibrary, ATopThatIsOnlyDeclaredIsNotPrecompiled) {
  ExpectNotPrecompiled("extern module top;\n", "top", 0);
}

TEST(ExternInALibrary, AModuleThatIsOnlyDeclaredIsNotPrecompiled) {
  ExpectNotPrecompiled(
      "extern module leaf(input logic a);\n"
      "module top;\n"
      "  leaf l(.a(1'b0));\n"
      "endmodule\n",
      "leaf", 3);
}

TEST(ExternInALibrary, AnInterfaceThatIsOnlyDeclaredIsNotPrecompiled) {
  ExpectNotPrecompiled(
      "extern interface ifc;\n"
      "module top;\n"
      "  ifc i();\n"
      "endmodule\n",
      "ifc", 3);
}

TEST(ExternInALibrary, AProgramThatIsOnlyDeclaredIsNotPrecompiled) {
  ExpectNotPrecompiled(
      "extern program pgm;\n"
      "module top;\n"
      "  pgm p();\n"
      "endmodule\n",
      "pgm", 3);
}

TEST(ExternInALibrary, APrimitiveThatIsOnlyDeclaredIsNotPrecompiled) {
  ExpectNotPrecompiled(
      "extern primitive ubuf(output o, input i);\n"
      "module top;\n"
      "  wire y, a;\n"
      "  ubuf u(y, a);\n"
      "endmodule\n",
      "ubuf", 4);
}

TEST(SeparateCompilationBinding, APrimitiveInstanceWithADelayIsCheckedToo) {
  ExpectNotPrecompiled(
      "module top;\n"
      "  wire y, a;\n"
      "  ubuf #5 (y, a);\n"
      "endmodule\n",
      "ubuf", 3);
}

constexpr std::string_view kTopDeclaringItsLeaf =
    "module top;\n"
    "  extern module leaf(input logic a);\n"
    "  leaf l(.a(1'b0));\n"
    "endmodule\n";

TEST(ExternInALibrary, ACellDeclaredInsideItsUserIsNotPrecompiledByThat) {
  ExpectNotPrecompiled(kTopDeclaringItsLeaf, "leaf", 3);
}

TEST(ExternInALibrary, ACellDeclaredInsideItsUserIsBoundWhenPrecompiled) {
  HeldLibrary held;
  held.Hold(kLeaf, "rtlLib");
  held.Hold(kTopDeclaringItsLeaf, "rtlLib");
  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  EXPECT_TRUE(BindsTheLeaf(h));
}

TEST(SeparateCompilationBinding, APrimitiveOfAnotherNameIsNotTheMissingCell) {
  ExpectNotPrecompiled(
      "primitive ubuf(output o, input i);\n"
      "  table\n"
      "    0 : 0;\n"
      "    1 : 1;\n"
      "  endtable\n"
      "endprimitive\n"
      "module top;\n"
      "  gone g();\n"
      "endmodule\n",
      "gone", 8);
}

constexpr std::string_view kTopWithAnElse =
    "module top;\n"
    "  if (0) begin : g\n"
    "  end else begin : h\n"
    "    leaf l(.a(1'b0));\n"
    "  end\n"
    "endmodule\n";

TEST(SeparateCompilationBinding, CellInAnElseGenerateIsCheckedBeforeBinding) {
  ExpectNotPrecompiled(kTopWithAnElse, "leaf", 4);
}

TEST(SeparateCompilationBinding, CellInAnElseGenerateIsBound) {
  HeldLibrary held;
  held.Hold(kLeaf, "rtlLib");
  held.Hold(kTopWithAnElse, "rtlLib");
  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  const RtlirDesign* design = h.binder.Bind({"top"});
  ASSERT_FALSE(h.diag.HasErrors());
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(design->all_modules.contains("leaf"));
}

TEST(SeparateCompilationBinding, ALibraryThatFailsPartwayIsReported) {
  HeldLibrary held;
  held.Hold(kLeaf, "rtlLib");
  const std::string kWhole = held.Bytes();
  HeldBind h;
  EXPECT_FALSE(h.Load(kWhole.substr(0, kWhole.size() - 1)));
  EXPECT_TRUE(ReportedError(h.diag.Diagnostics(),
                            "no cells read from library 'held.dpl'", 0, ""));
}

}  // namespace
