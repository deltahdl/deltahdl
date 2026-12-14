#pragma once

#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "common/envelope_viewport.h"
#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "helpers_viewport_envelopes.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

inline std::string ProtectDirective(std::string_view expressions) {
  std::string text = "`pragma protect ";
  text.append(expressions).append("\n");
  return text;
}

inline std::string ViewportOf(std::string_view object,
                              std::string_view access) {
  std::string expression = "viewport = ( object = \"";
  expression.append(object).append("\" , access = \"");
  expression.append(access).append("\" )");
  return ProtectDirective(expression);
}

inline constexpr std::string_view kEnvelopeOpening =
    "`pragma protect begin_protected\n";

inline std::string SealedEnvelopeHeadedBy(
    std::string_view header,
    std::string_view sealed = "module sealed_m; endmodule\n") {
  std::string region = "`pragma protect begin\n";
  region.append(sealed).append("`pragma protect end\n");
  std::string envelope = Sealed(region);
  EXPECT_EQ(envelope.rfind(kEnvelopeOpening, 0), 0U) << envelope;
  envelope.insert(kEnvelopeOpening.size(), header);
  return envelope;
}

inline constexpr std::string_view kEnvelopeSourcePrefix =
    "<protected envelope at";

struct ReadingViewports {
  SourceManager mgr;
  ReadTrackedDiagEngine diag{mgr};
  Diagnosed diagnosed{diag};
  Preprocessor pp{mgr, diag, HoldingTheEnvelopeKey()};
  std::string text;

  explicit ReadingViewports(const std::string& src) {
    text = pp.Preprocess(mgr.AddFile("<test>", src));
  }

  static PreprocConfig HoldingTheEnvelopeKey() {
    PreprocConfig config;
    config.protect_key = std::string(kViewportEnvelopeKey);
    return config;
  }

  const std::vector<EnvelopeViewport>& Recorded() const {
    return mgr.Viewports();
  }

  size_t Count() const { return mgr.Viewports().size(); }

  std::vector<uint32_t> EnvelopeSources() const {
    std::vector<uint32_t> sources;
    for (uint32_t id = 1; id <= mgr.LastFileId(); ++id) {
      if (mgr.FilePath(id).rfind(kEnvelopeSourcePrefix, 0) == 0) {
        sources.push_back(id);
      }
    }
    return sources;
  }

  std::vector<std::string> ObjectsFrom(uint32_t source) const {
    std::vector<std::string> objects;
    for (const EnvelopeViewport& viewport : mgr.Viewports()) {
      if (viewport.first_source == source) objects.push_back(viewport.object);
    }
    return objects;
  }
};
