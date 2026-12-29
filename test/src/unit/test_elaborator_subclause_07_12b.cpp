#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_array_method_places.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

struct NameTheIteratorHides {
  std::string_view before;
  std::string_view declared;
  std::string_view inside;
  std::string_view outside;
  std::string_view message;
  std::string_view subclause;
};

constexpr NameTheIteratorHides kNamesTheIteratorHides[] = {
    {.before = "",
     .declared = "int a[3], s; chandle {X};",
     .inside = "initial s = a.sum{I} with ($bits({X})) +",
     .outside = "$bits({X});",
     .message = "'$bits' takes only an operand of a bit-stream type",
     .subclause = "20.6.2"},
    {.before = "",
     .declared = "int a[2][4], s; typedef int {X}[];",
     .inside = "initial s = a.sum{I} with ($bits({X})) +",
     .outside = "$bits({X});",
     .message = "'$bits' cannot be applied directly to dynamically sized type "
                "'{X}'",
     .subclause = "20.6.2"},
    {.before = "interface class IC; endclass ",
     .declared = "int a[3], s; IC {X};",
     .inside = "initial s = a.sum{I} with ($bits({X})) +",
     .outside = "$bits({X});",
     .message = "'$bits' shall not be applied to interface class object '{X}'",
     .subclause = "20.6.2"},
    {.before = "",
     .declared = "int a[3], s; string {X};",
     .inside = "initial s = a.sum{I} with ($bits($random({X}))) +",
     .outside = "$random({X});",
     .message =
         "$random cannot take its seed from a variable that is not integral",
     .subclause = "20.14.1"},
    {.before = "",
     .declared = "int a[2][4], s; typedef int {X}[];",
     .inside = "initial s = a.sum{I} with ($size({X})) +",
     .outside = "$size({X});",
     .message = "array query function '$size' cannot be applied directly to "
                "dynamically sized type '{X}'",
     .subclause = "20.7"},
    {.before = "",
     .declared = "int a[2][3][5], s; int {X}[3][];",
     .inside = "initial s = a.sum{I} with ($size({X}, 2)) +",
     .outside = "$size({X}, 2);",
     .message = "array query function '$size' cannot query variable-sized "
                "dimension 2 of array '{X}'",
     .subclause = "20.7.1"},
    {.before = "",
     .declared = "int a[3] = '{1, 1, 1}; int d[3][], s; parameter int {X} = 2;",
     .inside = "initial s = a.sum{I} with ($size(d, {X})) +",
     .outside = "$size(d, {X});",
     .message = "array query function '$size' cannot query variable-sized "
                "dimension 2 of array 'd'",
     .subclause = "20.7.1"},
    {.before = "",
     .declared = "int a[2][4], s; int {X}[string];",
     .inside = "initial s = a.sum{I} with ($size({X})) +",
     .outside = "$size({X});",
     .message = "array query function '$size' cannot be used on the "
                "associative dimension of '{X}'",
     .subclause = "20.7"},
    {.before = "",
     .declared = "int a[3], m[int], s; real {X};",
     .inside = "initial s = a.sum{I} with (m[{X}]) +",
     .outside = "m[{X}];",
     .message = "real or shortreal index is not allowed on integral-indexed "
                "associative array 'm'",
     .subclause = "7.8.4"},
    {.before = "",
     .declared = "typedef real r; int a[3], m[int], s; r {X};",
     .inside = "initial s = a.sum{I} with (m[{X}]) +",
     .outside = "m[{X}];",
     .message = "real or shortreal index is not allowed on integral-indexed "
                "associative array 'm'",
     .subclause = "7.8.4"},
    {.before = "",
     .declared = "int a[3], m[int], s;",
     .inside = "initial begin real {X}; s = a.sum{I} with (m[{X}]) +",
     .outside = "m[{X}]; end",
     .message = "real or shortreal index is not allowed on integral-indexed "
                "associative array 'm'",
     .subclause = "7.8.4"},
    {.before = "",
     .declared = "typedef struct packed {int f;} st; st a[2]; int m[int], s; "
                 "struct {real f;} {X};",
     .inside = "initial s = a.sum{I} with (m[{X}.f]) +",
     .outside = "m[{X}.f];",
     .message = "real or shortreal index is not allowed on integral-indexed "
                "associative array 'm'",
     .subclause = "7.8.4"},
    {.before = "",
     .declared = "string a[2], q[$]; int m[string], s; int {X};",
     .inside = "initial q = a.find{I} with (m[{X}] == 5);",
     .outside = "initial s = m[{X}];",
     .message = "string-indexed associative array 'm' shall be indexed by a "
                "string or string literal",
     .subclause = "7.8.2"},
    {.before = "",
     .declared = "int a[2][4], s; int {X}[string];",
     .inside = "initial s = a.sum{I} with ({X}[1]) +",
     .outside = "{X}[1];",
     .message = "string-indexed associative array '{X}' shall be indexed by a "
                "string or string literal",
     .subclause = "7.8.2"},
    {.before = "",
     .declared = "typedef struct {int m[2];} st; st a[2], q[$]; int s; "
                 "struct {int m[string];} {X};",
     .inside = "initial q = a.find{I} with ({X}.m[1] == 4);",
     .outside = "initial s = {X}.m[1];",
     .message = "shall be indexed by a string or string literal",
     .subclause = "7.8.2"},
    {.before = "class K; endclass class D; endclass ",
     .declared = "K a[2], q[$]; int m[K], s; D {X};",
     .inside = "initial q = a.find{I} with (m[{X}] == 4);",
     .outside = "initial s = m[{X}];",
     .message = "class-indexed associative array 'm' shall be indexed by an "
                "object of class 'K' or a derived class",
     .subclause = "7.8.3"},
    {.before = "",
     .declared = "int a[2][4], {X}[]; wire [31:0] y;",
     .inside = "assign y = a.sum{I} with ({X}[1]) +",
     .outside = "{X}[1];",
     .message = "element of dynamically sized array referenced outside a "
                "procedural block",
     .subclause = "6.21"},
    {.before = "class K; int f; endclass ",
     .declared = "typedef struct packed {int f;} st; st a[2]; K {X}; "
                 "wire [31:0] y;",
     .inside = "assign y = a.sum{I} with ({X}.f) +",
     .outside = "{X}.f;",
     .message = "member of a class object referenced outside a procedural "
                "block",
     .subclause = "6.21"},
    {.before = "interface I; logic [31:0] v; endinterface ",
     .declared = "int a[3]; virtual I {X}; wire [31:0] y, z;",
     .inside = "assign y = a.sum{I} with ({X} * 2);",
     .outside = "assign z = {X}.v;",
     .message = "virtual interface cannot be used in continuous assignment",
     .subclause = "25.9"},
    {.before = "interface I; logic [31:0] v; endinterface ",
     .declared = "int a[3], y; virtual I {X}; wire [31:0] z;",
     .inside = "always_comb y = a.sum{I} with ({X} * 2);",
     .outside = "assign z = {X}.v;",
     .message = "virtual interface cannot be used in continuous assignment",
     .subclause = "25.9"},
    {.before = "",
     .declared = "int a[3], s; logic [7:0] {X}; function automatic int "
                 "f(ref int v); return v + 1; endfunction",
     .inside = "initial s = a.sum{I} with (f({X})) +",
     .outside = "f({X});",
     .message = "ref argument 'v' of 'f' is passed '{X}', whose data type is "
                "not equivalent",
     .subclause = "13.5.2"},
    {.before = "",
     .declared = "int a[2][4], s; logic [7:0] {X}; function automatic int "
                 "f(ref int v); return v + 1; endfunction",
     .inside = "initial s = a.sum{I} with (f({X}[1])) +",
     .outside = "f({X}[1]);",
     .message = "a select of packed '{X}' cannot be passed by reference to "
                "argument 'v' of 'f'",
     .subclause = "13.5.2"}};

struct IteratorWritten {
  std::string_view arguments;
  std::string_view name;
};

constexpr IteratorWritten kIteratorsWritten[] = {
    {.arguments = "(x)", .name = "x"},
    {.arguments = "()", .name = "item"},
    {.arguments = "", .name = "item"}};

constexpr unsigned kInsideLine = 3;
constexpr unsigned kOutsideLine = 4;

TEST(ArrayMethodElaboration,
     AnIteratorHidesANameFromTheChecksOfItsWithExpression) {
  for (const NameTheIteratorHides& hidden : kNamesTheIteratorHides) {
    for (const IteratorWritten& written : kIteratorsWritten) {
      const std::string kSource = EveryMarkReplaced(
          EveryMarkReplaced(
              std::format("{}module t;\n  {}\n  {}\n    {}\nendmodule\n",
                          hidden.before, hidden.declared, hidden.inside,
                          hidden.outside),
              "{I}", written.arguments),
          "{X}", written.name);
      SCOPED_TRACE(kSource);
      ElabFixture f;
      ElaborateSrc(kSource, f);
      EXPECT_TRUE(ReportedError(
          f.diag.Diagnostics(),
          EveryMarkReplaced(std::string(hidden.message), "{X}", written.name),
          kOutsideLine, hidden.subclause));
      EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), kInsideLine));
    }
  }
}

}  // namespace
