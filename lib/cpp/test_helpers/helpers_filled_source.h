#pragma once

#include <format>
#include <string>
#include <vector>

inline std::string Filled(std::string source,
                          const std::vector<std::string>& parts) {
  for (const std::string& part : parts)
    source.replace(source.find('@'), 1, part);
  return source;
}

inline std::string SeventyDerivedClasses() {
  std::string classes;
  for (int i = 1; i <= 70; ++i)
    classes += std::format("endclass\nclass c{}_t extends c{}_t;\n", i, i - 1);
  return classes;
}
