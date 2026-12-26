#pragma once

#include <gtest/gtest.h>

#include <cstddef>
#include <initializer_list>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

inline constexpr std::string_view kWeakReferenceGivenNothing =
    "constructor of class 'weak_reference' takes at least 1 argument; 0 given";

inline constexpr std::string_view kSemaphorePutGivenTwo =
    "method 'put' of class 'semaphore' takes at most 1 argument; 2 given";

inline std::string MarkFilled(std::string design, std::string_view mark,
                              std::string_view text) {
  const std::size_t kAt = design.find(mark);
  return kAt == std::string::npos ? design
                                  : design.replace(kAt, mark.size(), text);
}

inline std::string StdObjectsHeldBy(const std::string& design,
                                    const std::string& statement) {
  const std::string kStatic =
      "static weak_reference #(C) w; static semaphore s;";
  return "class C; endclass\nclass U; endclass\nC c = new;\n" +
         MarkFilled(
             MarkFilled(MarkFilled(design, "{objects}",
                                   "weak_reference #(C) w; semaphore s;"),
                        "{statics}", kStatic),
             "{use}", "\n" + statement + "\n");
}

inline void ExpectStdReport(const std::string& design,
                            const std::string& statement,
                            std::string_view message,
                            std::string_view subclause) {
  const std::string kSource = StdObjectsHeldBy(design, statement);
  ElabFixture f;
  ElaborateSrc(kSource, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message,
                            LineHolding(kSource, statement), subclause))
      << kSource;
  EXPECT_EQ(f.diag.ErrorCount(), 1u) << kSource;
}

inline void ExpectStdObjectsJudged(const std::string& design,
                                   const std::string& path) {
  ExpectStdReport(design, path + "w = new;", kWeakReferenceGivenNothing, "G.7");
  ExpectStdReport(design, path + "s.put(1, 2);", kSemaphorePutGivenTwo, "G.3");
  for (const std::string& use : {path + "w = new(c);", path + "s.put(1);"}) {
    EXPECT_TRUE(ElabOk(StdObjectsHeldBy(design, use)))
        << StdObjectsHeldBy(design, use);
  }
}
