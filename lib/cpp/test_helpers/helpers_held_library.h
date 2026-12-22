#pragma once

#include <istream>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/source_mgr.h"
#include "elaborator/separate_compilation_bind.h"
#include "fixture_diagnosed.h"
#include "parser/ast_design.h"
#include "parser/precompiled_library.h"
#include "preprocessor/protect_license.h"

using namespace delta;

class HeldLibrary {
 public:
  void Hold(std::string_view source, std::string_view library,
            const PrecompiledDirectives& directives = {}) {
    PrecompiledLibrary::Write(held_, source, library, directives,
                              held_.str().empty());
  }

  std::string Bytes() const { return held_.str(); }

 private:
  std::ostringstream held_;
};

struct HeldCells {
  SourceManager mgr;
  Arena arena;
  GuardedDiagEngine diag{mgr};
  CompilationUnit target;
  std::vector<ProtectRuntimeLicense> licenses;

  bool LoadFrom(std::istream& is) {
    return PrecompiledLibrary::Load(is, "held.dpl",
                                    {target, mgr, arena, diag, licenses});
  }

  bool Load(const std::string& bytes) {
    std::istringstream is(bytes);
    return LoadFrom(is);
  }

  bool Load(const HeldLibrary& library) { return Load(library.Bytes()); }
};

struct HeldBind {
  SourceManager mgr;
  Arena arena;
  GuardedDiagEngine diag{mgr};
  SeparateCompilationBinder binder{mgr, arena, diag};

  bool Load(const std::string& bytes) {
    std::istringstream is(bytes);
    return binder.LoadLibrary(is, "held.dpl");
  }

  bool Load(const HeldLibrary& library) { return Load(library.Bytes()); }
};
