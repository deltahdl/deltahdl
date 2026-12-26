#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

namespace {

std::string ResultsOf(const std::string& steps) {
  SimFixture f;
  return RunCapture(
      "class C;\n  int x = 7;\nendclass\n"
      "class W extends weak_reference#(C);\n"
      "  function new(C o);\n    super.new(o);\n  endfunction\nendclass\n"
      "module t;\n  C c = new;\n  weak_reference #(C) wr;\n"
      "  initial begin\n" +
          steps + "  end\nendmodule\n",
      f);
}

TEST(WeakReferencePrototypeRun, AnActualIsBoundToReferentByName) {
  EXPECT_EQ(
      ResultsOf("wr = new(.referent(c));\n"
                "$write(\"%0d %0d\", wr.get() == c, wr.get() == null);\n"),
      "1 0");
}

TEST(WeakReferencePrototypeRun, ALocalsActualIsBoundToReferentByName) {
  EXPECT_EQ(ResultsOf("begin\n"
                      "  automatic weak_reference #(C) own =\n"
                      "      new(.referent(c));\n"
                      "  $write(\"%0d\", own.get() == c);\n"
                      "end\n"),
            "1");
}

TEST(WeakReferencePrototypeRun, AnActualIsBoundToObjByName) {
  EXPECT_EQ(ResultsOf("$write(\"%0d %0d\",\n"
                      "  weak_reference#(C)::get_id(.obj(c)) != 0,\n"
                      "  weak_reference#(C)::get_id(.obj(c)) ==\n"
                      "      weak_reference#(C)::get_id(c));\n"),
            "1 1");
}

TEST(WeakReferencePrototypeRun, AnIdentifierIsSixtyFourBits) {
  EXPECT_EQ(
      ResultsOf("$write(\"%0d\", $bits(weak_reference#(C)::get_id(c)));\n"),
      "64");
}

TEST(WeakReferencePrototypeRun, AnIdentifierIsSigned) {
  EXPECT_EQ(ResultsOf("wr = new(c);\n"
                      "$write(\"%0d %0d\",\n"
                      "  weak_reference#(C)::get_id(c) > -1,\n"
                      "  wr.get_id(c) > -1);\n"),
            "1 1");
}

TEST(WeakReferencePrototypeRun, GetIdIsCalledThroughAHandle) {
  EXPECT_EQ(ResultsOf("wr = new(c);\n"
                      "$write(\"%0d %0d\",\n"
                      "  wr.get_id(c) == weak_reference#(C)::get_id(c),\n"
                      "  wr.get_id(c) != 0);\n"),
            "1 1");
}

TEST(WeakReferencePrototypeRun, DISABLED_ADerivedClassInheritsGetAndClear) {
  EXPECT_EQ(ResultsOf("begin\n"
                      "  automatic W w = new(c);\n"
                      "  $write(\"%0d\", w.get() == c);\n"
                      "  w.clear();\n"
                      "  $write(\" %0d\", w.get() == null);\n"
                      "end\n"),
            "1 1");
}

TEST(WeakReferencePrototypeRun, AReferentMissingWhereBuildsDifferIsReported) {
  const std::string kHead =
      "class C; endclass\n"
      "module leaf #(bit P = 0);\n"
      "  if (P) begin : g\n"
      "    weak_reference #(C) w;\n"
      "  end else begin : g\n"
      "    mailbox #(int) w;\n"
      "  end\n"
      "endmodule\n"
      "module t;\n"
      "  for (genvar n = 0; n < 2; n++) begin : b\n"
      "    leaf #(n) i ();\n"
      "  end\n"
      "  C c = new;\n"
      "  initial begin\n";
  for (const std::string kUse : {"b[1].i.g.w = new;", "b[1].i.g.w = new(c);"}) {
    std::string source = kHead;
    source.append("    ").append(kUse).append("\n  end\nendmodule\n");
    SimFixture f;
    auto* design = ElaborateSrc(source, f);
    ASSERT_NE(design, nullptr);
    ASSERT_FALSE(f.has_errors);
    LowerAndRun(design, f);
    EXPECT_EQ(static_cast<bool>(
                  ReportedError(f.diag.Diagnostics(),
                                "weak_reference is given no object to refer to",
                                LineHolding(source, kUse), "G.7")),
              kUse == "b[1].i.g.w = new;")
        << kUse;
  }
}

}  // namespace
