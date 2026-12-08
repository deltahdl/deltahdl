#pragma once

#include <gtest/gtest.h>

#include <cstddef>
#include <iterator>
#include <span>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

struct ReturnedArrayKind {
  std::string_view tag;
  std::string_view dims;
  std::string_view pattern;
  std::string_view fill;
  std::string_view reads;
  std::string_view printed;
};

inline constexpr std::string_view kReturnWays[] = {"p", "n", "l"};

inline std::string ReplaceMarker(std::string text, std::string_view marker,
                                 std::string_view with) {
  for (std::size_t at = text.find(marker); at != std::string::npos;
       at = text.find(marker, at + with.size())) {
    text.replace(at, marker.size(), with);
  }
  return text;
}

inline std::string ReturnBody(const ReturnedArrayKind& kind,
                              std::string_view way, std::string_view name) {
  if (way == "p")
    return std::string("return ") + std::string(kind.pattern) + ";";
  if (way == "n") return ReplaceMarker(std::string(kind.fill), "{N}", name);
  const std::string kLocal = "l_" + std::string(kind.tag);
  return "t_" + std::string(kind.tag) + " " + kLocal + "; " +
         ReplaceMarker(std::string(kind.fill), "{N}", kLocal) + " return " +
         kLocal + ";";
}

inline std::string ReturnTypedefs(std::span<const ReturnedArrayKind> kinds) {
  std::string text;
  for (const ReturnedArrayKind& kind : kinds) {
    text += "  typedef int t_" + std::string(kind.tag) +
            std::string(kind.dims) + ";\n";
  }
  return text;
}

inline std::string ReturnFunctions(std::span<const ReturnedArrayKind> kinds,
                                   std::string_view qualifier,
                                   std::string_view lifetime) {
  std::string text;
  for (const ReturnedArrayKind& kind : kinds) {
    for (std::string_view way : kReturnWays) {
      const std::string kName = std::string(kind.tag) + std::string(way);
      text += "  " + std::string(qualifier) + "function " +
              std::string(lifetime) + "t_" + std::string(kind.tag) + " " +
              kName + "(); " + ReturnBody(kind, way, kName) + " endfunction\n";
    }
  }
  return text;
}

inline std::string ReturnVariables(std::span<const ReturnedArrayKind> kinds) {
  std::string text;
  for (const ReturnedArrayKind& kind : kinds) {
    text += "  int v_" + std::string(kind.tag) + std::string(kind.dims) + ";\n";
  }
  return text;
}

inline std::string ReturnReadFormat(std::string_view reads) {
  std::string format;
  for (std::size_t at = reads.find("{C}"); at != std::string_view::npos;
       at = reads.find("{C}", at + 1)) {
    format += "%0d ";
  }
  return format;
}

inline std::string ReturnReadLine(const ReturnedArrayKind& kind,
                                  const std::string& call) {
  const std::string kVar = "v_" + std::string(kind.tag);
  return "    $write(\"" + ReturnReadFormat(kind.reads) + "\", " +
         ReplaceMarker(std::string(kind.reads), "{C}", call) + "); " + kVar +
         " = " + call + "; $display(\"%p\", " + kVar + ");\n";
}

inline std::string ReturnReads(std::span<const ReturnedArrayKind> kinds,
                               std::string_view call_scope) {
  std::string text;
  for (const ReturnedArrayKind& kind : kinds) {
    for (std::string_view way : kReturnWays) {
      text +=
          ReturnReadLine(kind, std::string(call_scope) + std::string(kind.tag) +
                                   std::string(way) + "()");
    }
  }
  return text;
}

inline std::string ReturnExpected(std::span<const ReturnedArrayKind> kinds) {
  std::string text;
  for (const ReturnedArrayKind& kind : kinds) {
    for (std::size_t i = 0; i < std::size(kReturnWays); ++i) {
      text += std::string(kind.printed) + "\n";
    }
  }
  return text;
}

inline void ExpectEveryKindReturned(std::span<const ReturnedArrayKind> kinds,
                                    const std::string& src) {
  SimFixture f;
  EXPECT_EQ(RunCapture(src, f), ReturnExpected(kinds)) << src;
  EXPECT_FALSE(f.has_errors);
}

inline void ExpectEveryKindReturnedInAChecker(
    std::span<const ReturnedArrayKind> kinds) {
  std::string reads;
  std::string expected;
  for (const ReturnedArrayKind& kind : kinds) {
    const std::string_view kCounts =
        kind.printed.substr(0, kind.printed.find(" '"));
    for (std::string_view way : kReturnWays) {
      const std::string kCall = std::string(kind.tag) + std::string(way) + "()";
      reads += "    $display(\"" + ReturnReadFormat(kind.reads) + "\", " +
               ReplaceMarker(std::string(kind.reads), "{C}", kCall) + ");\n";
      expected += std::string(kCounts) + " \n";
    }
  }
  const std::string kSrc =
      "checker chk(input logic clk);\n" + ReturnTypedefs(kinds) +
      ReturnFunctions(kinds, "", "automatic ") + "  final begin\n" + reads +
      "  end\n"
      "endchecker\n"
      "module m;\n  logic clk;\n  chk c(clk);\n"
      "endmodule\n";
  SimFixture f;
  EXPECT_EQ(RunCaptureThroughFinals(ElaborateSrc, kSrc, f), expected) << kSrc;
  EXPECT_FALSE(f.has_errors);
}
