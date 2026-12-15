#pragma once

#include <string>

#include "helpers_text_section.h"

inline std::string VcdFileReaderSnippet(const std::string& tag,
                                        const std::string& file) {
  return "$display(\"" + tag + "-BEGIN\");\n" + "rfd = $fopen(\"" + file +
         "\", \"r\");\n" + "rch = $fgetc(rfd);\n" +
         "while (rch != -1) begin\n" + "  $write(\"%c\", rch);\n" +
         "  rch = $fgetc(rfd);\n" + "end\n" + "$fclose(rfd);\n" +
         "$display(\"" + tag + "-END\");\n";
}

inline std::string VcdMidRunSnapshot(const std::string& output,
                                     const std::string& tag) {
  return TextBetween(output, tag + "-BEGIN\n", tag + "-END");
}
