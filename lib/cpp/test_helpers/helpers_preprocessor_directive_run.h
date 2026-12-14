#pragma once

#include <string>

#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "helpers_envelope_probe.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

struct DirectiveRun {
  SourceManager mgr;
  DiagEngine diag{mgr};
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
    return OpenEnvelopesAfter(source, {}, first_path);
  }

  void ReadNextFile(const std::string& path, const std::string& src) {
    text += pp.Preprocess(mgr.AddFile(path, src));
  }
};
