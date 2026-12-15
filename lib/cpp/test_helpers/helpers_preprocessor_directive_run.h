#pragma once

#include <string>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "helpers_envelope_probe.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

struct DirectiveRun {
  SourceManager mgr;
  GuardedDiagEngine diag{mgr};
  Preprocessor pp{mgr, diag, {}};
  std::string text;
  std::string first_path = "<test>";
  std::string source;

  explicit DirectiveRun(const std::string& src) : source(src) {
    text = pp.Preprocess(mgr.AddFile(first_path, src));
  }

  DirectiveRun(const std::string& file, const std::string& src)
      : first_path(file), source(src) {
    text = pp.Preprocess(mgr.AddFile(first_path, src));
  }

  EnvelopeDepths Open() const {
    return OpenEnvelopesAfter(source, {}, first_path,
                              SourceErrors::kReadByTheCaller);
  }
};
