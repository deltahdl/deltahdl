#pragma once

#include <gtest/gtest.h>

#include <string>

#include "elaborator/elaborator.h"
#include "elaborator/rtlir.h"
#include "fixture_simulator.h"
#include "fixture_vpi_run.h"
#include "lexer/lexer.h"
#include "parser/parser.h"
#include "simulator/vpi_user.h"

using namespace delta;

class LibraryBindingVpiRun : public VpiDesignRun {
 protected:
  void RunUnderConfig(const std::string& src) {
    auto fid = f_.mgr.AddFile("<test>", src);
    Lexer lexer(f_.mgr.FileContent(fid), fid, f_.diag);
    Parser parser(lexer, f_.arena, f_.diag);
    auto* cu = parser.Parse();
    ASSERT_NE(cu, nullptr);
    ASSERT_FALSE(cu->configs.empty());
    Elaborator elab(f_.arena, f_.diag, cu);
    RtlirDesign* design = elab.Elaborate(cu->configs[0]);
    ASSERT_NE(design, nullptr);
    ASSERT_FALSE(f_.diag.HasErrors());
    LowerAndRun(design, f_);
  }

  static std::string StrOf(int property, const std::string& path) {
    vpiHandle obj = By(path);
    if (obj == nullptr) return "<no instance>";
    const char* text = vpi_get_str(property, obj);
    return text == nullptr ? "<null>" : text;
  }
};
