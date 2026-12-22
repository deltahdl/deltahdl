#include "parser/file_call_arguments.h"

#include <algorithm>
#include <cstddef>
#include <iterator>
#include <limits>
#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "parser/ast_expr.h"

namespace delta {

namespace {

constexpr size_t kAnyNumber = std::numeric_limits<size_t>::max();
constexpr size_t kFreadStart = 2;

struct FileCallForm {
  std::string_view callee;
  size_t least;
  size_t most;
  std::string_view form;
  Subclause subclause;
};

constexpr FileCallForm kFileCallForms[] = {
    {"$fopen", 1, 2, "$fopen takes a filename and an optional type",
     Subclause("21.3.1")},
    {"$fclose", 1, 1, "$fclose takes one descriptor", Subclause("21.3.1")},
    {"$fgetc", 1, 1, "$fgetc takes one file descriptor", Subclause("21.3.4")},
    {"$ungetc", 2, 2, "$ungetc takes a character and a file descriptor",
     Subclause("21.3.4")},
    {"$fgets", 2, 2, "$fgets takes a variable and a file descriptor",
     Subclause("21.3.4")},
    {"$fscanf", 2, kAnyNumber,
     "$fscanf takes a file descriptor, a format and the variables it fills",
     Subclause("21.3.4")},
    {"$sscanf", 2, kAnyNumber,
     "$sscanf takes a string, a format and the variables it fills",
     Subclause("21.3.4")},
    {"$fread", 2, 4,
     "$fread takes a variable or a memory, a file descriptor, and for a memory "
     "an optional start and count",
     Subclause("21.3.4")},
    {"$ftell", 1, 1, "$ftell takes one file descriptor", Subclause("21.3.5")},
    {"$fseek", 3, 3,
     "$fseek takes a file descriptor, an offset and an operation",
     Subclause("21.3.5")},
    {"$rewind", 1, 1, "$rewind takes one file descriptor", Subclause("21.3.5")},
    {"$fflush", 0, 1,
     "$fflush takes at most one multichannel or file descriptor",
     Subclause("21.3.6")},
    {"$ferror", 2, 2,
     "$ferror takes a file descriptor and a variable for the description",
     Subclause("21.3.7")},
    {"$feof", 1, 1, "$feof takes one file descriptor", Subclause("21.3.8")},
};

struct FileCallDestination {
  std::string_view callee;
  size_t index;
  std::string_view rule;
  Subclause subclause;
};

constexpr FileCallDestination kFileCallDestinations[] = {
    {"$fgets", 0, "the destination of $fgets must be a variable",
     Subclause("21.3.4")},
    {"$fread", 0, "the destination of $fread must be a variable or a memory",
     Subclause("21.3.4")},
    {"$ferror", 1,
     "$ferror takes a file descriptor and a variable for the description",
     Subclause("21.3.7")},
};

bool LeavesARequiredArgumentEmpty(const Expr& call) {
  for (size_t i = 0; i < call.args.size(); ++i) {
    const bool kMayBeEmpty = call.callee == "$fread" && i == kFreadStart;
    if (call.args[i] == nullptr && !kMayBeEmpty) return true;
  }
  return false;
}

bool IsWrittenAsAVariable(const Expr& e) {
  return e.kind == ExprKind::kIdentifier || e.kind == ExprKind::kSelect ||
         e.kind == ExprKind::kMemberAccess;
}

}  // namespace

void CheckFileCallArguments(const Expr& call, DiagEngine& diag) {
  const auto* form =
      std::ranges::find(kFileCallForms, call.callee, &FileCallForm::callee);
  if (form == std::end(kFileCallForms)) return;
  if (call.args.size() < form->least || call.args.size() > form->most ||
      LeavesARequiredArgumentEmpty(call)) {
    diag.Error(call.range.start, std::string(form->form), form->subclause);
    return;
  }
  const auto* written = std::ranges::find(kFileCallDestinations, call.callee,
                                          &FileCallDestination::callee);
  if (written == std::end(kFileCallDestinations)) return;
  if (IsWrittenAsAVariable(*call.args[written->index])) return;
  diag.Error(call.range.start, std::string(written->rule), written->subclause);
}

}  // namespace delta
