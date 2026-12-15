#pragma once

#include <gtest/gtest.h>

#include <algorithm>
#include <cctype>
#include <cstddef>
#include <cstdint>
#include <ios>
#include <iostream>
#include <sstream>
#include <streambuf>
#include <string>
#include <vector>

#include "fixture_simulator.h"

using namespace delta;

struct SeverityReport {
  uint64_t time = 0;
  std::string severity;
  std::string scope;
  uint32_t line = 0;
  std::string message;
};

inline bool IsSeverityWord(const std::string& word) {
  return word == "FATAL" || word == "ERROR" || word == "WARNING" ||
         word == "INFO";
}

inline bool AllDigits(const std::string& text) {
  return !text.empty() &&
         text.find_first_not_of("0123456789") == std::string::npos;
}

inline void SplitSeverityLocation(std::string head, SeverityReport& report) {
  const size_t kOpen = head.rfind(" (");
  if (kOpen != std::string::npos && head.back() == ')') {
    const size_t kColon = head.rfind(':');
    std::string line = kColon == std::string::npos
                           ? std::string()
                           : head.substr(kColon + 1, head.size() - kColon - 2);
    if (AllDigits(line)) report.line = static_cast<uint32_t>(std::stoul(line));
    head.resize(kOpen);
  }
  if (!head.empty()) report.scope = head.substr(1);
}

inline bool ParseSeverityReport(const std::string& text,
                                SeverityReport& report) {
  const size_t kClose = text.find("] ");
  if (text.empty() || text[0] != '[' || kClose == std::string::npos) {
    return false;
  }
  std::string time = text.substr(1, kClose - 1);
  const size_t kStart = kClose + 2;
  const size_t kEnd = std::min(text.find_first_of(" :", kStart), text.size());
  report.severity = text.substr(kStart, kEnd - kStart);
  if (!AllDigits(time) || !IsSeverityWord(report.severity)) return false;
  report.time = std::stoull(time);
  const size_t kMessage = text.find(": ", kEnd);
  if (kMessage == std::string::npos) {
    SplitSeverityLocation(text.substr(kEnd), report);
    return true;
  }
  report.message = text.substr(kMessage + 2);
  SplitSeverityLocation(text.substr(kEnd, kMessage - kEnd), report);
  return true;
}

inline std::vector<SeverityReport> SeverityReportsIn(
    const std::string& printed) {
  std::vector<SeverityReport> reports;
  std::istringstream lines(printed);
  for (std::string line; std::getline(lines, line);) {
    SeverityReport report;
    if (ParseSeverityReport(line, report)) reports.push_back(report);
  }
  return reports;
}

inline bool NamesASeverity(const std::string& line) {
  std::string word;
  for (size_t i = 0; i <= line.size(); ++i) {
    const char kChar = i < line.size() ? line[i] : ' ';
    if (kChar == '$' || std::isalnum(static_cast<unsigned char>(kChar)) != 0) {
      word.push_back(
          static_cast<char>(std::toupper(static_cast<unsigned char>(kChar))));
      continue;
    }
    if (IsSeverityWord(word)) return true;
    word.clear();
  }
  return false;
}

inline void ExpectEverySeverityParsed(const std::string& printed) {
  std::istringstream lines(printed);
  for (std::string line; std::getline(lines, line);) {
    SeverityReport report;
    EXPECT_TRUE(!NamesASeverity(line) || ParseSeverityReport(line, report))
        << "a printed line names a severity but does not read as a report: "
        << line;
  }
}

inline std::string SeverityMessages(
    const std::vector<SeverityReport>& reports) {
  std::string text;
  for (const SeverityReport& report : reports) {
    text.append(report.severity);
    if (!report.message.empty()) text.append(": ").append(report.message);
    text.push_back('\n');
  }
  return text;
}

class SeverityCapture : public std::streambuf {
 public:
  SeverityCapture(std::string& own, std::string& merged)
      : own_(own), merged_(merged) {}

 protected:
  int_type overflow(int_type ch) override {
    if (traits_type::eq_int_type(ch, traits_type::eof())) {
      return traits_type::not_eof(ch);
    }
    const char kChar = traits_type::to_char_type(ch);
    own_.push_back(kChar);
    merged_.push_back(kChar);
    return ch;
  }

  std::streamsize xsputn(const char* s, std::streamsize n) override {
    own_.append(s, static_cast<size_t>(n));
    merged_.append(s, static_cast<size_t>(n));
    return n;
  }

 private:
  std::string& own_;
  std::string& merged_;
};

struct ReportedRun {
  std::string out;
  std::string err;
  std::string printed;
  std::vector<SeverityReport> reports;
};

inline ReportedRun RunReported(const std::string& src, SimFixture& f,
                               bool through_finals = false) {
  ReportedRun run;
  SeverityCapture out(run.out, run.printed);
  SeverityCapture err(run.err, run.printed);
  std::streambuf* old_out = std::cout.rdbuf(&out);
  std::streambuf* old_err = std::cerr.rdbuf(&err);
  f.diag.Engine().SetQuiet(true);
  auto* design = ElaborateSrc(src, f);
  EXPECT_NE(design, nullptr);
  if (design != nullptr) {
    LowerAndRun(design, f);
    if (through_finals) f.scheduler.EndSimulation();
  }
  std::cerr.rdbuf(old_err);
  std::cout.rdbuf(old_out);
  ExpectEverySeverityParsed(run.printed);
  run.reports = SeverityReportsIn(run.printed);
  return run;
}

inline std::string ReportedMessages(const std::string& src) {
  SimFixture f;
  return SeverityMessages(RunReported(src, f).reports);
}
