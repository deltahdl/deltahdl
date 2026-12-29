#include <gtest/gtest.h>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(DisableInAFunction, ATaskAndABlockOfAnotherProcedureEnd) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module top;\n"
                "  int n, r;\n"
                "  task t(); #10 $display(\"t done\"); endtask\n"
                "  function int stop_t(); n = 1; disable t; n += 10; return 5; "
                "endfunction\n"
                "  function void stop_blk(); disable outer.blk; endfunction\n"
                "  function void stop_all(); disable whole; endfunction\n"
                "  initial begin t(); $display(\"t back at %0d\", $time); end\n"
                "  initial begin : outer\n"
                "    begin : blk #10 $display(\"blk done\"); end\n"
                "    $display(\"after blk at %0d\", $time);\n"
                "  end\n"
                "  initial begin : whole #10 $display(\"whole done\"); end\n"
                "  initial begin\n"
                "    #3 r = stop_t();\n"
                "    #1 stop_blk();\n"
                "    #1 stop_all();\n"
                "    #1 $display(\"n=%0d r=%0d\", n, r);\n"
                "  end\n"
                "endmodule\n",
                f),
            "t back at 3\n"
            "after blk at 4\n"
            "n=11 r=5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DisableInAFunction, TheNameIsFoundFromTheFunctionsOwnInstance) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module child #(parameter int ID = 0);\n"
          "  task t(); #10 $display(\"%0d.t done\", ID); endtask\n"
          "  function void stop(); disable t; endfunction\n"
          "  initial begin t(); $display(\"%0d back at %0d\", ID, $time); end\n"
          "endmodule\n"
          "module top;\n"
          "  child #(1) u();\n"
          "  child #(2) v();\n"
          "  task t(); #10 $display(\"top.t done\"); endtask\n"
          "  function void stop_u(); disable u.t; endfunction\n"
          "  initial begin t(); $display(\"top back at %0d\", $time); end\n"
          "  initial begin #3 stop_u(); #1 v.stop(); end\n"
          "endmodule\n",
          f),
      "1 back at 3\n"
      "2 back at 4\n"
      "top.t done\n"
      "top back at 10\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DisableInAFunction, AGenerateBlocksFunctionEndsItsOwnBlocksBlock) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module top;\n"
          "  for (genvar i = 0; i < 2; i++) begin : g\n"
          "    initial begin : b #10 $display(\"g[%0d].b ran on\", i); end\n"
          "    function void stop(); disable b; endfunction\n"
          "  end\n"
          "  initial begin : b #20 $display(\"top.b ran on\"); end\n"
          "  initial #3 g[1].stop();\n"
          "endmodule\n",
          f),
      "g[0].b ran on\n"
      "top.b ran on\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DisableInAFunction, APackagesFunctionEndsThePackagesTask) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p;\n"
          "  task t(); #10 $display(\"t done\"); endtask\n"
          "  function void stop(); disable t; endfunction\n"
          "endpackage\n"
          "module top;\n"
          "  initial begin p::t(); $display(\"back at %0d\", $time); end\n"
          "  initial #3 p::stop();\n"
          "endmodule\n",
          f),
      "back at 3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DisableInAFunction, ATaskOrAMethodMayCallTheFunction) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module top;\n"
          "  task t1(); #10 $display(\"t1 done\"); endtask\n"
          "  task t2(); #10 $display(\"t2 done\"); endtask\n"
          "  function void stop1(); disable t1; endfunction\n"
          "  function void stop2(); disable t2; endfunction\n"
          "  task go(); #3 stop1(); #2 $display(\"go ends at %0d\", $time); "
          "endtask\n"
          "  class C;\n"
          "    function void run(); stop2(); endfunction\n"
          "  endclass\n"
          "  C c = new;\n"
          "  initial begin t1(); $display(\"t1 back at %0d\", $time); end\n"
          "  initial begin t2(); $display(\"t2 back at %0d\", $time); end\n"
          "  initial begin go(); c.run(); end\n"
          "endmodule\n",
          f),
      "t1 back at 3\n"
      "go ends at 5\n"
      "t2 back at 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DisableInAFunction, AClassFunctionEndsWhatTheModuleAroundItRuns) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module top;\n"
                "  task t(); #10 $display(\"t done\"); endtask\n"
                "  class C;\n"
                "    function void stop(); disable t; endfunction\n"
                "    static function void stop_blk(); disable outer.blk; "
                "endfunction\n"
                "  endclass\n"
                "  C c = new;\n"
                "  initial begin t(); $display(\"t back at %0d\", $time); end\n"
                "  initial begin : outer\n"
                "    begin : blk #10 $display(\"blk done\"); end\n"
                "    $display(\"after blk at %0d\", $time);\n"
                "  end\n"
                "  initial begin #3 c.stop(); #1 C::stop_blk(); end\n"
                "endmodule\n",
                f),
            "t back at 3\n"
            "after blk at 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DisableInAFunction, ABlockOfTheCallerIsNotTheOneNamed) {
  {
    SimFixture f;
    EXPECT_EQ(
        RunCapture("module top;\n"
                   "  function void stop(); disable x; endfunction\n"
                   "  initial begin : x #10 $display(\"top.x ran on\"); end\n"
                   "  initial begin : caller\n"
                   "    fork\n"
                   "      begin : x #10 $display(\"caller.x ran on\"); end\n"
                   "    join_none\n"
                   "    #3 stop();\n"
                   "  end\n"
                   "endmodule\n",
                   f),
        "caller.x ran on\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
  {
    SimFixture f;
    EXPECT_EQ(
        RunCapture("module top;\n"
                   "  class C;\n"
                   "    function void stop(); disable x; endfunction\n"
                   "  endclass\n"
                   "  C c = new;\n"
                   "  initial begin : x #10 $display(\"top.x ran on\"); end\n"
                   "  initial begin : caller\n"
                   "    fork\n"
                   "      begin : x #10 $display(\"caller.x ran on\"); end\n"
                   "    join_none\n"
                   "    #3 c.stop();\n"
                   "  end\n"
                   "endmodule\n",
                   f),
        "caller.x ran on\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
  {
    SimFixture f;
    EXPECT_EQ(
        RunCapture("module top;\n"
                   "  class C;\n"
                   "    task stop(); disable x; endtask\n"
                   "  endclass\n"
                   "  C c = new;\n"
                   "  initial begin : x #10 $display(\"top.x ran on\"); end\n"
                   "  initial begin : caller\n"
                   "    fork\n"
                   "      begin : x #10 $display(\"caller.x ran on\"); end\n"
                   "    join_none\n"
                   "    #3 c.stop();\n"
                   "  end\n"
                   "endmodule\n",
                   f),
        "caller.x ran on\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(DisableInAFunction, AMethodsFinishedBlockHidesTheModulesBlock) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  class C;\n"
                 "    int n;\n"
                 "    function void run();\n"
                 "      begin : b n = 1; end\n"
                 "      disable b;\n"
                 "      begin : outer\n"
                 "        begin : b n = 2; end\n"
                 "        disable b;\n"
                 "        n = 3;\n"
                 "      end\n"
                 "      $display(\"n=%0d\", n);\n"
                 "    endfunction\n"
                 "  endclass\n"
                 "  C c = new;\n"
                 "  initial begin : b #10 $display(\"top.b ran on\"); end\n"
                 "  initial #3 c.run();\n"
                 "endmodule\n",
                 f),
      "n=3\n"
      "top.b ran on\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DisableInAFunction, AFunctionCalledInAGenerateBlockEndsTheModulesBlock) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  function void stop(); disable b; endfunction\n"
                       "  initial begin : b\n"
                       "    #10 $display(\"top ran on\");\n"
                       "  end\n"
                       "  for (genvar i = 0; i < 2; i++) begin : g\n"
                       "    initial begin : b\n"
                       "      #(10 + i) $display(\"%0d ran on\", i);\n"
                       "    end\n"
                       "    if (i == 1) initial #3 stop();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 ran on\n"
            "1 ran on\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DisableByAPath, ABlockInAGenerateBlockEnds) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  if (1) begin : h\n"
                 "    initial begin : p\n"
                 "      assert #0 (0) else $display(\"h reported\");\n"
                 "      #5 $display(\"h ran on\");\n"
                 "    end\n"
                 "  end\n"
                 "  for (genvar i = 0; i < 3; i++) begin : g\n"
                 "    initial begin : p\n"
                 "      assert #0 (0) else $display(\"%0d reported\", i);\n"
                 "      #5 $display(\"%0d ran on\", i);\n"
                 "    end\n"
                 "  end\n"
                 "  initial #0 begin\n"
                 "    disable h.p;\n"
                 "    disable g[1].p;\n"
                 "    disable top.g[2].p;\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "0 reported\n"
      "0 ran on\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DisableByAPath, ABlockInAnInstancesGenerateBlockEnds) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module child #(parameter int ID = 0);\n"
                 "  for (genvar i = 1; i < 2; i++) begin : g\n"
                 "    if (1) begin : h\n"
                 "      initial begin : p\n"
                 "        assert #0 (0) else $display(\"%0d reported\", ID);\n"
                 "        #(ID) $display(\"%0d ran on\", ID);\n"
                 "      end\n"
                 "    end\n"
                 "  end\n"
                 "endmodule\n"
                 "module top;\n"
                 "  child #(5) u();\n"
                 "  child #(6) v();\n"
                 "  initial #0 disable v.g[1].h.p;\n"
                 "endmodule\n",
                 f),
      "5 reported\n"
      "5 ran on\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DisableByAPath, ABlockOfAnInstanceInAGenerateBlockEnds) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module child #(parameter int ID = 0);\n"
                 "  initial begin : p\n"
                 "    assert #0 (0) else $display(\"%0d reported\", ID);\n"
                 "    #5 $display(\"%0d ran on\", ID);\n"
                 "  end\n"
                 "endmodule\n"
                 "module top;\n"
                 "  for (genvar i = 0; i < 2; i++) begin : g\n"
                 "    child #(i) u();\n"
                 "  end\n"
                 "  initial #0 disable g[1].u.p;\n"
                 "endmodule\n",
                 f),
      "0 reported\n"
      "0 ran on\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DisableByAPath, AnInstanceEndsABlockOfTheGenerateBlockAroundIt) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module child #(parameter bit STOP = 0);\n"
                 "  if (STOP) initial #0 disable p;\n"
                 "endmodule\n"
                 "module top;\n"
                 "  for (genvar i = 0; i < 2; i++) begin : g\n"
                 "    child #(i) u();\n"
                 "    initial begin : p\n"
                 "      assert #0 (0) else $display(\"%0d reported\", i);\n"
                 "      #5 $display(\"%0d ran on\", i);\n"
                 "    end\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "0 reported\n"
      "0 ran on\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DisableByAPath, AnUpwardNameMayBeginWithTheModulesName) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module child #(parameter bit STOP = 0);\n"
                 "  if (STOP) initial #0 disable mid.p;\n"
                 "endmodule\n"
                 "module mid #(parameter int ID = 0, parameter bit STOP = 0);\n"
                 "  child #(STOP) c();\n"
                 "  initial begin : p\n"
                 "    assert #0 (0) else $display(\"%0d reported\", ID);\n"
                 "    #(ID) $display(\"%0d ran on\", ID);\n"
                 "  end\n"
                 "endmodule\n"
                 "module top;\n"
                 "  mid #(5, 0) a();\n"
                 "  mid #(6, 1) b();\n"
                 "endmodule\n",
                 f),
      "5 reported\n"
      "5 ran on\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DisableByAPath, AGenerateBlocksTaskEndsInThatBlockAlone) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  for (genvar i = 0; i < 2; i++) begin : g\n"
                       "    task t();\n"
                       "      #10 $display(\"%0d done\", i);\n"
                       "    endtask\n"
                       "    initial begin\n"
                       "      t();\n"
                       "      $display(\"%0d back at %0d\", i, $time);\n"
                       "    end\n"
                       "  end\n"
                       "  function void stop(); disable g[1].t; endfunction\n"
                       "  initial #3 stop();\n"
                       "endmodule\n",
                       f),
            "1 back at 3\n"
            "0 done\n"
            "0 back at 10\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DisableByAPath, ABlockOfAnInterfaceEndsThroughAPort) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("interface ifc #(parameter int ID = 0);\n"
                 "  initial begin : p\n"
                 "    assert #0 (0) else $display(\"%0d reported\", ID);\n"
                 "    #(ID) $display(\"%0d ran on\", ID);\n"
                 "  end\n"
                 "endinterface\n"
                 "module user(interface i);\n"
                 "  initial #0 disable i.p;\n"
                 "endmodule\n"
                 "module top;\n"
                 "  ifc #(5) a();\n"
                 "  ifc #(6) b();\n"
                 "  user u(.i(b));\n"
                 "endmodule\n",
                 f),
      "5 reported\n"
      "5 ran on\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DisableByAPath, ABlockOfAnInterfaceEndsThroughAVirtualInterface) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("interface ifc #(parameter int ID = 0);\n"
                 "  initial begin : p\n"
                 "    assert #0 (0) else $display(\"%0d reported\", ID);\n"
                 "    #(ID) $display(\"%0d ran on\", ID);\n"
                 "  end\n"
                 "endinterface\n"
                 "module top;\n"
                 "  ifc #(5) a();\n"
                 "  ifc #(6) b();\n"
                 "  virtual ifc #(6) v = b;\n"
                 "  initial #0 disable v.p;\n"
                 "endmodule\n",
                 f),
      "5 reported\n"
      "5 ran on\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
