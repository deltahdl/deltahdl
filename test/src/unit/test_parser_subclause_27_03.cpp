#include <gtest/gtest.h>

#include <algorithm>
#include <string>
#include <vector>

#include "fixture_parser.h"
#include "helpers_parser_verify.h"
#include "helpers_reported_error.h"
#include "parser/ast_module.h"

using namespace delta;

namespace {

TEST(GenerateRegion, DirectRegionNestingRejected) {
  auto r = Parse(
      "module m;\n"
      "  generate\n"
      "    generate\n"
      "    endgenerate\n"
      "  endgenerate\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags,
      "this generate region opens inside another one, which is not allowed", 3,
      "27.3"));
}

TEST(GenerateRegion, RegionNestedInGenerateIfBodyRejected) {
  auto r = Parse(
      "module m;\n"
      "  generate\n"
      "    if (1) begin\n"
      "      generate\n"
      "      endgenerate\n"
      "    end\n"
      "  endgenerate\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags,
      "this generate region opens inside another one, which is not allowed", 4,
      "27.3"));
}

TEST(GenerateRegion, GenerateRegionAtModuleScopeAllowedOncePerSibling) {
  EXPECT_TRUE(
      ParseOk("module m;\n"
              "  generate\n"
              "    wire a;\n"
              "  endgenerate\n"
              "  generate\n"
              "    wire b;\n"
              "  endgenerate\n"
              "endmodule\n"));
}

TEST(GenerateRegion, MissingEndgenerateRejected) {
  auto r = Parse(
      "module m;\n"
      "  generate\n"
      "    wire w;\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags, "expected 'endgenerate', got 'endmodule'",
                            4, "27.3"));
}

TEST(GenerateRegion,
     MissingEndgenerateLeavesTheEnclosingEndmoduleToItsOwnProduction) {
  auto r = Parse(
      "module m;\n"
      "  generate\n"
      "    wire w;\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags, "expected 'endgenerate', got 'endmodule'",
                            4, "27.3"));
  EXPECT_EQ(r.diags.size(), 1u);
}

TEST(GenerateRegion, MissingEndInAGenerateBlockNamesTheEndgenerate) {
  auto r = Parse(
      "module m;\n"
      "  generate\n"
      "    if (1) begin\n"
      "      wire w;\n"
      "  endgenerate\n"
      "endmodule\n");
  EXPECT_TRUE(
      ReportedError(r.diags, "expected 'end', got 'endgenerate'", 5, "27.3"));
  EXPECT_EQ(r.diags.size(), 1u);
}

TEST(GenerateCaseConstruct, MissingEndInACaseItemNamesTheEndcase) {
  auto r = Parse(
      "module m;\n"
      "  case (1)\n"
      "    0: begin\n"
      "      wire w;\n"
      "  endcase\n"
      "endmodule\n");
  EXPECT_TRUE(
      ReportedError(r.diags, "expected 'end', got 'endcase'", 5, "27.3"));
  EXPECT_EQ(r.diags.size(), 1u);
}

TEST(GenerateRegion, OptionalRegionKeywordsProduceSameItems) {
  auto with_region = Parse(
      "module m;\n"
      "  generate\n"
      "    if (1) begin : blk\n"
      "      wire w;\n"
      "    end\n"
      "  endgenerate\n"
      "endmodule\n");
  auto without_region = Parse(
      "module m;\n"
      "  if (1) begin : blk\n"
      "    wire w;\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(with_region.cu, nullptr);
  ASSERT_NE(without_region.cu, nullptr);
  EXPECT_FALSE(with_region.has_errors);
  EXPECT_FALSE(without_region.has_errors);
  ASSERT_EQ(with_region.cu->modules[0]->items.size(),
            without_region.cu->modules[0]->items.size());
  EXPECT_EQ(with_region.cu->modules[0]->items[0]->kind,
            without_region.cu->modules[0]->items[0]->kind);
}

TEST(GenerateRegion, EmptyRegionProducesNoItems) {
  auto r = Parse(
      "module m;\n"
      "  generate\n"
      "  endgenerate\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(r.cu->modules[0]->items.empty());
}

TEST(GenerateCaseConstruct, ValueAndDefaultItemsParse) {
  auto r = Parse(
      "module m;\n"
      "  parameter SEL = 0;\n"
      "  case (SEL)\n"
      "    0, 1: begin : lo\n"
      "      wire a;\n"
      "    end\n"
      "    default: begin : hi\n"
      "      wire b;\n"
      "    end\n"
      "  endcase\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* mod = r.cu->modules[0];
  ModuleItem* gen_case = nullptr;
  for (auto* it : mod->items) {
    if (it->kind == ModuleItemKind::kGenerateCase) gen_case = it;
  }
  ASSERT_NE(gen_case, nullptr);
  ASSERT_EQ(gen_case->gen_case_items.size(), 2u);
  EXPECT_EQ(gen_case->gen_case_items[0].patterns.size(), 2u);
  EXPECT_FALSE(gen_case->gen_case_items[0].is_default);
  EXPECT_TRUE(gen_case->gen_case_items[1].is_default);
}

TEST(GenerateIfConstruct, IfElseBlocksParse) {
  auto r = Parse(
      "module m;\n"
      "  if (1) begin : t\n"
      "    wire a;\n"
      "  end else begin : f\n"
      "    wire b;\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* mod = r.cu->modules[0];
  ASSERT_EQ(mod->items.size(), 1u);
  EXPECT_EQ(mod->items[0]->kind, ModuleItemKind::kGenerateIf);
  EXPECT_NE(mod->items[0]->gen_cond, nullptr);
  ASSERT_NE(mod->items[0]->gen_else, nullptr);
  EXPECT_FALSE(mod->items[0]->gen_else->gen_body.empty());
}

TEST(GenerateIfConstruct, MissingEndBeforeElseNamesTheElseKeyword) {
  auto r = Parse(
      "module m;\n"
      "  if (1) begin\n"
      "    wire w;\n"
      "  else begin\n"
      "    wire x;\n"
      "  end\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags, "expected 'end', got 'else'", 4, "27.3"));
  EXPECT_EQ(r.diags.size(), 1u);
}

TEST(GenerateIfConstruct, MissingEndBeforeElseStillReadsTheElseBranch) {
  auto r = Parse(
      "module m;\n"
      "  if (1) begin\n"
      "    wire w;\n"
      "  else begin\n"
      "    wire x;\n"
      "  end\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags, "expected 'end', got 'else'", 4, "27.3"));
  ASSERT_NE(r.cu, nullptr);
  auto* mod = r.cu->modules[0];
  ASSERT_EQ(mod->items.size(), 1u);
  ASSERT_EQ(mod->items[0]->gen_body.size(), 1u);
  ASSERT_NE(mod->items[0]->gen_else, nullptr);
  EXPECT_EQ(mod->items[0]->gen_else->gen_body.size(), 1u);
}

TEST(GenerateLoopConstruct, ForWithInlineGenvarParsesAllClauses) {
  auto r = Parse(
      "module m;\n"
      "  for (genvar i = 0; i < 2; i = i + 1) begin : g\n"
      "    wire a;\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* mod = r.cu->modules[0];
  ModuleItem* loop = nullptr;
  for (auto* it : mod->items) {
    if (it->kind == ModuleItemKind::kGenerateFor) loop = it;
  }
  ASSERT_NE(loop, nullptr);
  EXPECT_NE(loop->gen_init, nullptr);
  EXPECT_NE(loop->gen_cond, nullptr);
  EXPECT_NE(loop->gen_step, nullptr);
}

TEST(GenerateRegion, MalformedGenerateRegionNames27_3) {
  auto r = Parse(
      "module m;\n"
      "  generate\n");
  EXPECT_TRUE(ReportedError(r.diags, "expected 'endgenerate'", 3, "27.3"));
}

TEST(GenerateItemContent, DesignElementDeclaredInAGenerateBlockIsReported) {
  auto r = Parse(
      "module m;\n"
      "  if (1) begin : g\n"
      "    module inner; endmodule\n"
      "    program p; endprogram\n"
      "    interface i; endinterface\n"
      "    checker c; endchecker\n"
      "  end\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags,
                            "'module' declares a design element, which is not "
                            "an item of a generate block or region",
                            3, "27.3"));
  EXPECT_TRUE(ReportedError(r.diags,
                            "'program' declares a design element, which is not "
                            "an item of a generate block or region",
                            4, "27.3"));
  EXPECT_TRUE(ReportedError(r.diags,
                            "'interface' declares a design element, which is "
                            "not an item of a generate block or region",
                            5, "27.3"));
  EXPECT_FALSE(ReportedError(r.diags, "declares a design element", 6, "27.3"));
}

TEST(GenerateItemContent, DesignElementDeclaredInAGenerateRegionIsReported) {
  auto r = Parse(
      "module m;\n"
      "  generate\n"
      "    macromodule inner; endmodule\n"
      "  endgenerate\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags,
                            "'macromodule' declares a design element, which is "
                            "not an item of a generate block or region",
                            3, "27.3"));
}

TEST(GenerateItemContent, DesignElementAsASingleItemGenerateBodyIsReported) {
  auto r = Parse(
      "module m;\n"
      "  for (genvar k = 0; k < 2; k++)\n"
      "    module inner; endmodule\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags,
                            "'module' declares a design element, which is not "
                            "an item of a generate block or region",
                            3, "27.3"));
}

TEST(GenerateItemContent, NestedModuleAndGenerateInterfaceClassAreAccepted) {
  auto r = Parse(
      "module m;\n"
      "  module inner; endmodule\n"
      "  if (1) begin : g\n"
      "    interface class ic; endclass\n"
      "  end\n"
      "endmodule\n");
  EXPECT_FALSE(r.has_errors);
}

TEST(GenerateRegion, RegionInACaseGenerateBlockIsReported) {
  auto r = Parse(
      "module m;\n"
      "  generate endgenerate\n"
      "  case (1)\n"
      "    1: begin : g\n"
      "      generate endgenerate\n"
      "    end\n"
      "    default: ;\n"
      "  endcase\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags,
                            "this generate region opens inside a generate "
                            "block; a generate region stands only directly in "
                            "the body of a module, interface, program or "
                            "checker",
                            5, "27.3"));
  EXPECT_EQ(r.diags.size(), 1u);
}

TEST(GenerateRegion, RegionInAnInterfaceProgramOrCheckerBlockIsReported) {
  auto r = Parse(
      "interface i;\n"
      "  generate endgenerate\n"
      "  if (1) begin : g\n"
      "    generate endgenerate\n"
      "  end\n"
      "endinterface\n"
      "program p;\n"
      "  generate endgenerate\n"
      "  if (1) begin : g\n"
      "    generate endgenerate\n"
      "  end\n"
      "endprogram\n"
      "checker c;\n"
      "  generate endgenerate\n"
      "  if (1) begin : g\n"
      "    generate endgenerate\n"
      "  end\n"
      "endchecker\n");
  for (int line : {4, 10, 16}) {
    EXPECT_TRUE(ReportedError(r.diags,
                              "this generate region opens inside a generate "
                              "block; a generate region stands only directly "
                              "in the body of a module, interface, program or "
                              "checker",
                              line, "27.3"));
  }
  EXPECT_EQ(r.diags.size(), 3u);
}

TEST(GenerateRegion, MissingEndgenerateInAnInterfaceProgramOrChecker) {
  struct Case {
    const char* src;
    const char* msg;
  };
  const Case kCases[] = {
      {"interface i;\n  generate\n    wire w;\nendinterface\n",
       "expected 'endgenerate', got 'endinterface'"},
      {"program p;\n  generate\n    logic w;\nendprogram\n",
       "expected 'endgenerate', got 'endprogram'"},
      {"checker c;\n  generate\n    logic w;\nendchecker\n",
       "expected 'endgenerate', got 'endchecker'"},
  };
  for (const auto& c : kCases) {
    auto r = Parse(c.src);
    EXPECT_TRUE(ReportedError(r.diags, c.msg, 4, "27.3")) << c.src;
    EXPECT_EQ(r.diags.size(), 1u) << c.src;
  }
}

TEST(GenerateRegion, MissingEndInAGenerateBlockOutsideARegionIsReported) {
  struct Case {
    const char* src;
    const char* msg;
  };
  const Case kCases[] = {
      {"module m;\n  if (1) begin\n    wire w;\nendmodule\n",
       "expected 'end', got 'endmodule'"},
      {"interface i;\n  if (1) begin\n    wire w;\nendinterface\n",
       "expected 'end', got 'endinterface'"},
      {"program p;\n  if (1) begin\n    logic w;\nendprogram\n",
       "expected 'end', got 'endprogram'"},
      {"checker c;\n  if (1) begin\n    logic w;\nendchecker\n",
       "expected 'end', got 'endchecker'"},
  };
  for (const auto& c : kCases) {
    auto r = Parse(c.src);
    EXPECT_TRUE(ReportedError(r.diags, c.msg, 4, "27.3")) << c.src;
    EXPECT_EQ(r.diags.size(), 1u) << c.src;
  }
}

TEST(GenerateRegion, ClosedRegionInAnInterfaceProgramOrCheckerIsAccepted) {
  auto r = Parse(
      "interface i;\n  generate\n    wire w;\n  endgenerate\nendinterface\n"
      "program p;\n  generate\n    logic w;\n  endgenerate\nendprogram\n"
      "checker c;\n  generate\n    logic w;\n  endgenerate\nendchecker\n");
  EXPECT_FALSE(r.has_errors);
}

TEST(GenerateItemContent, NullItemsInAGenerateBlockAndRegionAreAccepted) {
  auto r = Parse(
      "module m;\n"
      "  if (1) begin : g\n"
      "    wire a;\n"
      "    ;\n"
      "    wire b;\n"
      "  end\n"
      "  generate\n"
      "    ;\n"
      "    wire c;\n"
      "  endgenerate\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  const auto& items = r.cu->modules[0]->items;
  ASSERT_EQ(items.size(), 2u);
  EXPECT_EQ(items[0]->kind, ModuleItemKind::kGenerateIf);
  EXPECT_EQ(items[0]->gen_body.size(), 2u);
  EXPECT_EQ(items[1]->kind, ModuleItemKind::kNetDecl);
}

TEST(GenerateItemContent, NullItemsInInterfaceProgramAndCheckerBlocks) {
  auto r = Parse(
      "interface i;\n"
      "  if (1) begin : g ; end\n"
      "  generate ; endgenerate\n"
      "endinterface\n"
      "program p;\n"
      "  if (1) begin : g ; end\n"
      "  generate ; endgenerate\n"
      "endprogram\n"
      "checker c;\n"
      "  if (1) begin : g ; end\n"
      "  generate ; endgenerate\n"
      "endchecker\n");
  EXPECT_FALSE(r.has_errors);
}

TEST(GenerateItemContent, NullItemAtModuleLevelAndAsASingleItemBody) {
  auto r = Parse(
      "module m;\n"
      "  ;\n"
      "  for (genvar k = 0; k < 2; k++) ;\n"
      "  if (1) ; else ;\n"
      "  case (1) 1: ; endcase\n"
      "endmodule\n");
  EXPECT_FALSE(r.has_errors);
}

TEST(GenerateItemContent, ItemsOfEveryReachedKindAreAcceptedInABlock) {
  auto r = Parse(
      "module leaf; endmodule\n"
      "program pg; endprogram\n"
      "module chk; endmodule\n"
      "module m;\n"
      "  if (1) begin : g\n"
      "    genvar gv;\n"
      "    task automatic t; endtask\n"
      "    import \"DPI-C\" function int c_abs(int x);\n"
      "    covergroup cg; endgroup\n"
      "    final $display(\"f\");\n"
      "    pg pi();\n"
      "    bind leaf chk ck();\n"
      "    (* keep *) logic att;\n"
      "    for (gv = 0; gv < 1; gv++) begin : l end\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  const ModuleDecl* m = nullptr;
  for (auto* mod : r.cu->modules) {
    if (mod->name == "m") m = mod;
  }
  ASSERT_NE(m, nullptr);
  ASSERT_EQ(m->items.size(), 1u);
  std::vector<ModuleItemKind> kinds;
  bool attribute_kept = false;
  for (auto* item : m->items[0]->gen_body) {
    kinds.push_back(item->kind);
    if (item->kind == ModuleItemKind::kVarDecl && item->name == "att") {
      attribute_kept = !item->attrs.empty();
    }
  }
  for (auto kind :
       {ModuleItemKind::kTaskDecl, ModuleItemKind::kDpiImport,
        ModuleItemKind::kCovergroupDecl, ModuleItemKind::kFinalBlock,
        ModuleItemKind::kModuleInst, ModuleItemKind::kBindDirective,
        ModuleItemKind::kVarDecl, ModuleItemKind::kGenerateFor}) {
    EXPECT_NE(std::ranges::find(kinds, kind), kinds.end())
        << static_cast<int>(kind);
  }
  EXPECT_TRUE(attribute_kept);
}

TEST(GenerateItemContent, DesignElementDeclaredInACheckerBlockIsReported) {
  auto r = Parse(
      "checker c;\n"
      "  if (1) begin : g\n"
      "    module mm; endmodule\n"
      "    interface ii; endinterface\n"
      "    program pp; endprogram\n"
      "    checker cc; endchecker\n"
      "  end\n"
      "endchecker\n");
  EXPECT_TRUE(ReportedError(r.diags,
                            "'module' declares a design element, which is not "
                            "an item of a generate block or region",
                            3, "27.3"));
  EXPECT_TRUE(ReportedError(r.diags,
                            "'interface' declares a design element, which is "
                            "not an item of a generate block or region",
                            4, "27.3"));
  EXPECT_TRUE(ReportedError(r.diags,
                            "'program' declares a design element, which is not "
                            "an item of a generate block or region",
                            5, "27.3"));
}

TEST(GenerateItemContent, ALabelledAssertionIsASingleItemBody) {
  auto r = Parse(
      "module m;\n"
      "  logic clk, a;\n"
      "  if (1) chk: assert property (@(posedge clk) a);\n"
      "endmodule\n");
  EXPECT_FALSE(r.has_errors);
  auto* gen = FindItemByKind(r, ModuleItemKind::kGenerateIf);
  ASSERT_NE(gen, nullptr);
  EXPECT_FALSE(gen->gen_body_has_begin_end);
  EXPECT_TRUE(gen->name.empty());
  ASSERT_EQ(gen->gen_body.size(), 1u);
  EXPECT_EQ(gen->gen_body[0]->name, "chk");
}

TEST(GenerateBlockSyntax, AnItemListTheFileEndsInIsRejected) {
  auto r = Parse(
      "module m;\n"
      "  if (1) begin\n"
      "    wire w;");
  EXPECT_TRUE(ReportedError(r.diags, "expected 'end', got EOF", 3, "27.3"));
}

const char* const kBodyHeads[] = {
    "  if (1) ",
    "  if (0) begin end else ",
    "  if (0) begin end else if (1) ",
    "  for (genvar i = 0; i < 2; i++) ",
};

const char* const kElements[] = {"module", "interface", "checker"};

std::string BlockIn(const std::string& element, const std::string& head,
                    const std::string& block) {
  return element + " e;\n" + head + "\n" + block + "\nend" + element + "\n";
}

void ExpectEveryBlock(const std::string& block, bool accepted,
                      const char* message) {
  auto check = [&](const std::string& src) {
    auto r = Parse(src);
    EXPECT_EQ(r.has_errors, !accepted) << src;
    if (!accepted) {
      EXPECT_TRUE(ReportedError(r.diags, message, 3, "27.3")) << src;
    }
  };
  for (const char* element : kElements) {
    for (const char* head : kBodyHeads) check(BlockIn(element, head, block));
    check(BlockIn(element, "  case (1) 1:", block + " endcase"));
    check(BlockIn(element, "  case (1) default:", block + " endcase"));
  }
}

TEST(GenerateBlockSyntax, AColonBehindBeginNeedsAName) {
  ExpectEveryBlock("begin : var logic v; end", false,
                   "expected identifier, got 'var'");
  ExpectEveryBlock("begin : end", false, "expected identifier, got 'end'");
  ExpectEveryBlock("begin : ; end", false, "expected identifier, got ';'");
}

TEST(GenerateBlockSyntax, ANumberIsNoNameOfABlock) {
  auto r = Parse(
      "module m;\n"
      "  if (1) begin : 5\n"
      "  end\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags, "expected identifier, got integer literal",
                            2, "27.3"));
}

TEST(GenerateBlockSyntax, ANamedAndAnUnnamedBlockAreAccepted) {
  ExpectEveryBlock("begin : g var logic v; end", true, "");
  ExpectEveryBlock("begin var logic v; end", true, "");
  ExpectEveryBlock("begin : g end : g", true, "");
  ExpectEveryBlock("g : begin end : g", true, "");
}

}  // namespace
