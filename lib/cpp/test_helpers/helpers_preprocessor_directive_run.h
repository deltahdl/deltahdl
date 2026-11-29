#pragma once

#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_envelope.h"
#include "preprocessor/protect_keywords.h"

using namespace delta;

struct DirectiveRun {
  SourceManager mgr;
  DiagEngine diag{mgr};
  Preprocessor pp{mgr, diag, {}};
  std::string text;

  explicit DirectiveRun(const std::string& src) {
    text = pp.Preprocess(mgr.AddFile("<test>", src));
  }

  DirectiveRun(const std::string& path, const std::string& src) {
    text = pp.Preprocess(mgr.AddFile(path, src));
  }

  void ReadNextFile(const std::string& path, const std::string& src) {
    text += pp.Preprocess(mgr.AddFile(path, src));
  }

  ProtectKeywordValue ValueOf(std::string_view keyword) const {
    return pp.ProtectKeywords().ValueOf(keyword);
  }

  const ProtectEnvelopeState& Envelopes() const {
    return pp.ProtectEnvelopes();
  }
};
