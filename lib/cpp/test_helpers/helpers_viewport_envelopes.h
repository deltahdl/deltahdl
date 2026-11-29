#pragma once

#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "preprocessor/protect_processing.h"

using namespace delta;

inline constexpr std::string_view kViewportEnvelopeKey =
    "viewport-exchange-key";

inline constexpr std::string_view kContainsNothing =
    "which is not an object contained within its envelope";

inline std::string ViewportLine(std::string_view object) {
  return "`pragma protect viewport = (object = \"" + std::string(object) +
         "\", access = \"r\")\n";
}

inline std::string Sealed(const std::string& authored) {
  return EncryptEnvelopes(authored, kViewportEnvelopeKey);
}

inline bool ContainsNothingReported(const DiagEngine& diag) {
  for (const auto& d : diag.Diagnostics()) {
    if (d.message.find(kContainsNothing) != std::string::npos) return true;
  }
  return false;
}

inline std::string ModuleEnvelopeNaming(std::string_view object) {
  return "`pragma protect begin\n" + ViewportLine(object) +
         "module secret(input a, output y);\n"
         "  wire inner;\n"
         "  leaf u();\n"
         "  assign y = a;\n"
         "endmodule\n"
         "module leaf;\n"
         "  logic q;\n"
         "endmodule\n"
         "`pragma protect end\n"
         "module other;\n"
         "  logic q;\n"
         "endmodule\n"
         "module t;\n"
         "  wire a, y;\n"
         "  secret s(.a(a), .y(y));\n"
         "  other o();\n"
         "endmodule\n";
}

inline std::string EnvelopeInsideModuleNaming(std::string_view object) {
  return "module secret;\n"
         "  wire outer;\n"
         "`pragma protect begin\n" +
         ViewportLine(object) +
         "  wire inner;\n"
         "`pragma protect end\n"
         "endmodule\n"
         "module t;\n"
         "  secret s();\n"
         "endmodule\n";
}
