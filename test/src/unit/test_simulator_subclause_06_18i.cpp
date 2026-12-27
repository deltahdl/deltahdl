#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

void ExpectTaken(std::string_view declared, std::string_view run,
                 std::string_view output) {
  for (std::string_view taking :
       {"typedef p.t w; w v;",
        "class K; typedef p.t w; w v; endclass K k = new;"}) {
    const bool kInClass = taking.starts_with("class");
    std::string source("interface i; ");
    source.append(declared).append(" endinterface\nmodule sub(i p); ");
    source.append(taking).append("\n  initial begin ");
    std::string statements(run);
    for (std::size_t at = statements.find('@'); at != std::string::npos;
         at = statements.find('@'))
      statements.replace(at, 1, kInClass ? "k.v" : "v");
    source.append(statements).append(" end\nendmodule\n");
    source.append("module top; i n(); sub s(n); endmodule\n");
    SCOPED_TRACE(source);
    SimFixture f;
    EXPECT_EQ(RunCapture(source, f), output);
    EXPECT_FALSE(f.has_errors);
  }
}

constexpr std::string_view kFill = "@ = '1; $display(\"%0d\", @);";

TEST(ForwardTypeThroughPortSim, TheDefinitionAfterItIsTaken) {
  ExpectTaken("typedef t; typedef logic [6:0] t;", kFill, "127\n");
  ExpectTaken("typedef t; typedef t; typedef logic [6:0] t;", kFill, "127\n");
  ExpectTaken("typedef struct t; typedef struct {logic [6:0] a; int k;} t;",
              "@.a = '1; @.k = 5; $display(\"%0d %0d\", @.a, @.k);", "127 5\n");
  ExpectTaken("typedef enum t; typedef enum logic [2:0] {A = 1, B = 6} t;",
              "@ = @.last(); $display(\"%s %0d\", @.name(), @);", "B 6\n");
}

TEST(ForwardTypeThroughPortSim, TheDefinitionBeforeItIsTaken) {
  ExpectTaken("typedef logic [6:0] t; typedef t;", kFill, "127\n");
  ExpectTaken("typedef t; typedef logic [6:0] t; typedef t;", kFill, "127\n");
}

}  // namespace
