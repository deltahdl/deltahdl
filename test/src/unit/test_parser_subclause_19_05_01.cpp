#include <gtest/gtest.h>

#include "fixture_program.h"
#include "parser/ast_covergroup.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"

using namespace delta;

namespace {

TEST_F(VerifyParseTest, CovergroupWithBins) {
  auto* unit = Parse(R"(
    module m;
      covergroup cg @(posedge clk);
        coverpoint addr {
          bins low = {[0:15]};
          bins high = {[16:31]};
        }
      endgroup
    endmodule
  )");
  ASSERT_EQ(unit->modules.size(), 1u);
}

TEST_F(VerifyParseTest, BinsValueFormsTree) {
  auto* unit = Parse(R"(
    module m;
      int v;
      real r;
      int set[$];
      bit en;
      covergroup cg;
        coverpoint v {
          bins lo = {[$:10]};
          bins hi = {[20:$]};
          bins s = set iff (en);
          bins g = (1 => 3 [-> 2] => 5);
        }
        coverpoint r {
          bins near = {[1.0 +/- 0.5]};
          bins pct = {[10.0 +%- 5.0]};
        }
      endgroup
    endmodule
  )");
  EXPECT_FALSE(diag_.HasErrors());
  const CovergroupDecl* cg = nullptr;
  for (const ModuleItem* item : unit->modules[0]->items) {
    if (item->kind == ModuleItemKind::kCovergroupDecl) cg = item->covergroup;
  }
  ASSERT_NE(cg, nullptr);
  ASSERT_EQ(cg->items.size(), 2u);
  const CoverPointDecl* v = cg->items[0].cover_point;
  ASSERT_EQ(v->bins.size(), 4u);
  EXPECT_EQ(v->bins[0].ranges[0].kind, CovergroupValueRangeKind::kRange);
  EXPECT_EQ(v->bins[0].ranges[0].lo, nullptr);
  EXPECT_NE(v->bins[0].ranges[0].hi, nullptr);
  EXPECT_NE(v->bins[1].ranges[0].lo, nullptr);
  EXPECT_EQ(v->bins[1].ranges[0].hi, nullptr);
  EXPECT_EQ(v->bins[2].kind, BinsOrOptionsKind::kSetExpression);
  EXPECT_NE(v->bins[2].iff, nullptr);
  ASSERT_EQ(v->bins[3].transitions.size(), 1u);
  EXPECT_EQ(v->bins[3].transitions[0].steps[1].repetition,
            TransRepetition::kGoto);
  const CoverPointDecl* r = cg->items[1].cover_point;
  ASSERT_EQ(r->bins.size(), 2u);
  EXPECT_EQ(r->bins[0].ranges[0].kind,
            CovergroupValueRangeKind::kAbsoluteTolerance);
  EXPECT_EQ(r->bins[1].ranges[0].kind,
            CovergroupValueRangeKind::kRelativeTolerance);
}

TEST_F(VerifyParseTest, ASetExpressionMayBeginWithTheRoot) {
  auto* unit = Parse(R"(
    module m;
      int v;
      int q[$];
      covergroup cg;
        coverpoint v {
          bins s[] = $root.m.q;
          bins t[] = q;
        }
      endgroup
    endmodule
  )");
  EXPECT_FALSE(diag_.HasErrors());
  const CovergroupDecl* cg = nullptr;
  for (const ModuleItem* item : unit->modules[0]->items) {
    if (item->kind == ModuleItemKind::kCovergroupDecl) cg = item->covergroup;
  }
  ASSERT_NE(cg, nullptr);
  ASSERT_EQ(cg->items.size(), 1u);
  const CoverPointDecl* v = cg->items[0].cover_point;
  ASSERT_EQ(v->bins.size(), 2u);
  for (const BinsOrOptions& bins : v->bins) {
    EXPECT_EQ(bins.kind, BinsOrOptionsKind::kSetExpression) << bins.name;
    EXPECT_NE(bins.set_expr, nullptr) << bins.name;
  }
}

}  // namespace
