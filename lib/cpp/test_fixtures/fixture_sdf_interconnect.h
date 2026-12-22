#pragma once

#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_sdf_design.h"
#include "simulator/sdf_parser.h"
#include "simulator/specify.h"
#include "simulator/specify_sdf.h"

using namespace delta;

struct SdfInterconnectDesign : SdfDesign {
  bool Build(const std::string& src) {
    if (!SdfDesign::Lower(src)) return false;
    mgr.BindDesignInterconnect(CollectInterconnectTopology(*cu, Top()));
    return true;
  }

  SdfAnnotationResult Annotate(const std::string& sdf,
                               SdfMtm mtm = SdfMtm::kTypical) {
    SdfFile file;
    EXPECT_TRUE(ParseSdf(sdf, file));
    return AnnotateSdfToManager(file, mgr, mtm);
  }

  const InterconnectDelay* Load(std::string_view source,
                                std::string_view load) const {
    return mgr.FindInterconnectDelay(source, load);
  }
};

inline std::string SdfDelay(const std::string& body,
                            const std::string& version = {}) {
  std::string out = "(DELAYFILE ";
  if (!version.empty()) out += "(SDFVERSION \"" + version + "\") ";
  out += "(CELL (CELLTYPE \"top\") (INSTANCE top) (DELAY (ABSOLUTE " + body +
         "))))";
  return out;
}
