#pragma once

#include <string>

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
  const std::string kBeginMarker = tag + "-BEGIN\n";
  auto b = output.find(kBeginMarker);
  auto e = output.find(tag + "-END");
  if (b == std::string::npos || e == std::string::npos) {
    return "<no-snapshot>";
  }
  b += kBeginMarker.size();
  return output.substr(b, e - b);
}
