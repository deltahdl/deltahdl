#pragma once

#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

namespace delta {

struct MailboxMethod {
  std::string_view name;
  std::string_view subclause;
  bool returns_a_status = false;
};

inline constexpr std::string_view kUnpackedMessages[] = {
    "arr",    "arr[0:1]",   "arr[1+:2]", "arr[2-:2]", "q",
    "q[0:1]", "d",          "d[0:1]",    "aa",        "m[1]",
    "m[0:0]", "rows[1]",    "s",         "s.arr",     "s.arr[0:1]",
    "s.in",   "sa[0]",      "sq[0]",     "un",        "ua[1]",
    "o.arr",  "o.arr[0:1]", "o.m[1]",    "oa[0:1]",   "oa[0].arr"};

inline constexpr std::string_view kSingularVariables[] = {
    "v",       "o",          "arr[0]",   "q[0]",      "d[0]",   "aa[3]",
    "m[1][0]", "rows[1][0]", "s.x",      "s.arr[0]",  "s.in.a", "sa[0].a",
    "sq[0].a", "o.x",        "o.arr[0]", "o.m[1][0]", "oa[0]",  "pa[0]"};

inline constexpr std::string_view kUnpackedResults[] = {
    "made()",
    "row()",
    "pk::made()",
    "o.held()",
    "o.rows()",
    "C::fresh()",
    "q.find(x) with (x > 1)",
    "q.unique()",
    "sq.pop_front()",
    "ok ? sa[0] : sa[1]",
    "ok ? (ok ? arr : arr) : arr",
    "ok ? '{a: 1, b: 2.0} : sa[0]",
    "(sa[0] = sa[1])",
    "const'(s)",
    "const'(arr)",
    "us_t'(sa[0])",
    "row_t'(rows[0])",
    "uu_t'(un)",
    "pk::pair_t'(sa[0])",
    "C::own_t'(sa[0])",
    "T'(sa[0])",
    "type(s)'(s)",
    "type(us_t)'(sa[0])",
    "type(m[1])'(rows[0])",
    "us_t'{a: 1, b: 2.0}",
    "row_t'{default: 0}",
    "pk::pair_t'{a: 1, b: 2.0}",
    "type(us_t)'{a: 1, b: 2.0}",
    "$sampled(s)",
    "$past(arr)"};

inline constexpr std::string_view kSingularResults[] = {"v[3:0]",
                                                        "v[1+:2]",
                                                        "pa[0].a",
                                                        "un.a",
                                                        "count()",
                                                        "row()[1]",
                                                        "made().a",
                                                        "pk::count()",
                                                        "o.first()",
                                                        "o.held().a",
                                                        "C::many()",
                                                        "q.size()",
                                                        "q.pop_front()",
                                                        "q.sum()",
                                                        "ok ? 1 : 2",
                                                        "ok ? o : null",
                                                        "(ok = 3)",
                                                        "(ok += 3)",
                                                        "ok == 3",
                                                        "const'(ok)",
                                                        "int'(2.5)",
                                                        "ps_t'(8'd1)",
                                                        "pk::nibble_t'(1)",
                                                        "C::word_t'(1)",
                                                        "N'(1)",
                                                        "8'(ok)",
                                                        "W'(ok)",
                                                        "(W + 1)'(ok)",
                                                        "signed'(v)",
                                                        "type(ok)'(1)",
                                                        "type(ps_t)'(8'd1)",
                                                        "ps_t'{a: 1, b: 2}",
                                                        "$sampled(ok)",
                                                        "$past(ok)",
                                                        "$random",
                                                        "{v, v}",
                                                        "-ok",
                                                        "null"};

inline constexpr std::string_view kMessagesWithoutAnOperand[] = {
    "$past()", "$past(, 1)", "$sampled()", "ok ? new : o", "const'(new)"};

inline std::string MailboxCallWith(const MailboxMethod& method,
                                   std::string_view message) {
  return std::format(R"sv(package pk;
  typedef struct {{ int a; real b; }} pair_t;
  typedef logic [3:0] nibble_t;
  function pair_t made(); pair_t p; return p; endfunction
  function int count(); return 1; endfunction
endpackage
module t #(type T = pk::pair_t, type N = int, parameter int W = 8);
  typedef pk::pair_t us_t;
  typedef struct packed {{ logic [3:0] a, b; }} ps_t;
  typedef struct {{ int arr[2]; int x; us_t in; }} s_t;
  typedef union {{ int a; real b; }} uu_t;
  typedef int row_t[2];
  class C;
    typedef us_t own_t;
    typedef int word_t;
    int arr[2]; int x; int m[2][2]; us_t pair;
    function us_t held(); return pair; endfunction
    function row_t rows(); return arr; endfunction
    function int first(); return arr[0]; endfunction
    static function us_t fresh(); us_t p; return p; endfunction
    static function int many(); return 2; endfunction
  endclass
  mailbox mb = new;
  int arr[4], q[$], d[], aa[int], m[2][2], ok;
  row_t rows[2];
  us_t sa[2], sq[$];
  uu_t un, ua[2];
  ps_t pa[2];
  s_t s;
  C o = new, oa[2];
  logic [7:0] v;
  bit clk;
  default clocking cb @(posedge clk); endclocking
  function us_t made(); return sa[0]; endfunction
  function row_t row(); return rows[0]; endfunction
  function int count(); return 1; endfunction
  initial {}mb.{}({});
endmodule
)sv",
                     method.returns_a_status ? "ok = " : "", method.name,
                     message);
}

inline std::string UnpackedMessageReport(const MailboxMethod& method) {
  return std::format(
      "message of mailbox method '{}' is of an unpacked aggregate type",
      method.name);
}

template <typename Messages>
void ExpectMessagesReported(const MailboxMethod& method,
                            const Messages& messages) {
  const std::string kReport = UnpackedMessageReport(method);
  for (std::string_view message : messages) {
    SCOPED_TRACE(message);
    const std::string kSource = MailboxCallWith(method, message);
    ElabFixture f;
    ElaborateSrc(kSource, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kReport,
                              LineHolding(kSource, "initial"),
                              method.subclause));
    EXPECT_EQ(f.diag.ErrorCount(), 1u);
  }
}

template <typename Messages>
void ExpectMessagesAccepted(const MailboxMethod& method,
                            const Messages& messages) {
  for (std::string_view message : messages) {
    SCOPED_TRACE(message);
    ElabFixture f;
    ElaborateSrc(MailboxCallWith(method, message), f);
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

}  // namespace delta
