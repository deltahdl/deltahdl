#include "parser/system_call_arguments.h"

#include <algorithm>
#include <cstddef>
#include <iterator>
#include <limits>
#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "parser/ast_expr.h"
#include "parser/expr_parser_internal.h"

namespace delta {

namespace {

constexpr size_t kAnyNumber = std::numeric_limits<size_t>::max();
constexpr size_t kFreadStart = 2;

struct SystemCallForm {
  std::string_view callee;
  size_t least;
  size_t most;
  std::string_view form;
  Subclause subclause;
};

constexpr SystemCallForm kSystemCallForms[] = {
    {"$cast", 2, 2,
     "$cast takes a destination variable and a source expression",
     Subclause("6.24.2")},
    {"$rtoi", 1, 1, "$rtoi takes exactly one argument", Subclause("20.5")},
    {"$itor", 1, 1, "$itor takes exactly one argument", Subclause("20.5")},
    {"$realtobits", 1, 1, "$realtobits takes exactly one argument",
     Subclause("20.5")},
    {"$bitstoreal", 1, 1, "$bitstoreal takes exactly one argument",
     Subclause("20.5")},
    {"$shortrealtobits", 1, 1, "$shortrealtobits takes exactly one argument",
     Subclause("20.5")},
    {"$bitstoshortreal", 1, 1, "$bitstoshortreal takes exactly one argument",
     Subclause("20.5")},
    {"$signed", 1, 1, "$signed takes exactly one argument", Subclause("20.5")},
    {"$unsigned", 1, 1, "$unsigned takes exactly one argument",
     Subclause("20.5")},
    {"$typename", 1, 1, "$typename takes exactly one argument",
     Subclause("20.6.1")},
    {"$bits", 1, 1, "$bits takes exactly one argument", Subclause("20.6.2")},
    {"$isunbounded", 1, 1, "$isunbounded takes exactly one argument",
     Subclause("20.6.3")},
    {"$clog2", 1, 1, "$clog2 takes exactly one argument", Subclause("20.8.1")},
    {"$ln", 1, 1, "$ln takes exactly one argument", Subclause("20.8.2")},
    {"$log10", 1, 1, "$log10 takes exactly one argument", Subclause("20.8.2")},
    {"$exp", 1, 1, "$exp takes exactly one argument", Subclause("20.8.2")},
    {"$sqrt", 1, 1, "$sqrt takes exactly one argument", Subclause("20.8.2")},
    {"$pow", 2, 2, "$pow takes exactly two arguments", Subclause("20.8.2")},
    {"$floor", 1, 1, "$floor takes exactly one argument", Subclause("20.8.2")},
    {"$ceil", 1, 1, "$ceil takes exactly one argument", Subclause("20.8.2")},
    {"$sin", 1, 1, "$sin takes exactly one argument", Subclause("20.8.2")},
    {"$cos", 1, 1, "$cos takes exactly one argument", Subclause("20.8.2")},
    {"$tan", 1, 1, "$tan takes exactly one argument", Subclause("20.8.2")},
    {"$asin", 1, 1, "$asin takes exactly one argument", Subclause("20.8.2")},
    {"$acos", 1, 1, "$acos takes exactly one argument", Subclause("20.8.2")},
    {"$atan", 1, 1, "$atan takes exactly one argument", Subclause("20.8.2")},
    {"$atan2", 2, 2, "$atan2 takes exactly two arguments", Subclause("20.8.2")},
    {"$hypot", 2, 2, "$hypot takes exactly two arguments", Subclause("20.8.2")},
    {"$sinh", 1, 1, "$sinh takes exactly one argument", Subclause("20.8.2")},
    {"$cosh", 1, 1, "$cosh takes exactly one argument", Subclause("20.8.2")},
    {"$tanh", 1, 1, "$tanh takes exactly one argument", Subclause("20.8.2")},
    {"$asinh", 1, 1, "$asinh takes exactly one argument", Subclause("20.8.2")},
    {"$acosh", 1, 1, "$acosh takes exactly one argument", Subclause("20.8.2")},
    {"$atanh", 1, 1, "$atanh takes exactly one argument", Subclause("20.8.2")},
    {"$countbits", 2, kAnyNumber,
     "'$countbits' requires at least one control_bit argument",
     Subclause("20.9")},
    {"$countones", 1, 1, "'$countones' takes exactly one argument",
     Subclause("20.9")},
    {"$onehot", 1, 1, "'$onehot' takes exactly one argument",
     Subclause("20.9")},
    {"$onehot0", 1, 1, "'$onehot0' takes exactly one argument",
     Subclause("20.9")},
    {"$isunknown", 1, 1, "'$isunknown' takes exactly one argument",
     Subclause("20.9")},
    {"$dist_uniform", 3, 3, "$dist_uniform takes exactly 3 arguments",
     Subclause("20.14.2")},
    {"$dist_normal", 3, 3, "$dist_normal takes exactly 3 arguments",
     Subclause("20.14.2")},
    {"$dist_exponential", 2, 2, "$dist_exponential takes exactly 2 arguments",
     Subclause("20.14.2")},
    {"$dist_poisson", 2, 2, "$dist_poisson takes exactly 2 arguments",
     Subclause("20.14.2")},
    {"$dist_chi_square", 2, 2, "$dist_chi_square takes exactly 2 arguments",
     Subclause("20.14.2")},
    {"$dist_t", 2, 2, "$dist_t takes exactly 2 arguments",
     Subclause("20.14.2")},
    {"$dist_erlang", 3, 3, "$dist_erlang takes exactly 3 arguments",
     Subclause("20.14.2")},
    {"$system", 0, 1, "$system takes no argument or one quoted command",
     Subclause("20.17.1")},
    {"$fopen", 1, 2, "$fopen takes a filename and an optional type",
     Subclause("21.3.1")},
    {"$fclose", 1, 1, "$fclose takes one descriptor", Subclause("21.3.1")},
    {"$swrite", 1, kAnyNumber, "$swrite takes an output variable",
     Subclause("21.3.3")},
    {"$swriteb", 1, kAnyNumber, "$swriteb takes an output variable",
     Subclause("21.3.3")},
    {"$swriteh", 1, kAnyNumber, "$swriteh takes an output variable",
     Subclause("21.3.3")},
    {"$swriteo", 1, kAnyNumber, "$swriteo takes an output variable",
     Subclause("21.3.3")},
    {"$sformat", 2, kAnyNumber,
     "$sformat takes an output variable and a format string",
     Subclause("21.3.3")},
    {"$sformatf", 1, kAnyNumber, "$sformatf takes a format string",
     Subclause("21.3.3")},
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
    {"$readmemb", 2, 4,
     "$readmemb takes a filename, a memory and an optional start address and "
     "finish address",
     Subclause("21.4")},
    {"$readmemh", 2, 4,
     "$readmemh takes a filename, a memory and an optional start address and "
     "finish address",
     Subclause("21.4")},
    {"$writememb", 2, 4,
     "$writememb takes a filename, a memory and an optional start address and "
     "finish address",
     Subclause("21.5")},
    {"$writememh", 2, 4,
     "$writememh takes a filename, a memory and an optional start address and "
     "finish address",
     Subclause("21.5")},
    {"$test$plusargs", 1, 1, "$test$plusargs takes one search string",
     Subclause("21.6")},
    {"$value$plusargs", 2, 2,
     "$value$plusargs takes a user string and a variable", Subclause("21.6")},
    {"$dumpfile", 0, 1, "$dumpfile takes at most one filename",
     Subclause("21.7.1.1")},
    {"$dumpvars", 0, kAnyNumber,
     "$dumpvars takes a level and then the modules and variables to dump",
     Subclause("21.7.1.2")},
    {"$dumpoff", 0, 0, "$dumpoff takes no arguments", Subclause("21.7.1.3")},
    {"$dumpon", 0, 0, "$dumpon takes no arguments", Subclause("21.7.1.3")},
    {"$dumpall", 0, 0, "$dumpall takes no arguments", Subclause("21.7.1.4")},
    {"$dumplimit", 1, 1, "$dumplimit takes one filesize",
     Subclause("21.7.1.5")},
    {"$dumpflush", 0, 0, "$dumpflush takes no arguments",
     Subclause("21.7.1.6")},
    {"$sdf_annotate", 1, 7,
     "$sdf_annotate takes an SDF file and up to six optional arguments",
     Subclause("32.9")},
};

constexpr std::string_view kNeverWithAnEmptyList[] = {
    "$dumpvars", "$dumpoff", "$dumpon", "$dumpall", "$dumpflush"};

bool IsWrittenAsAVariable(const Expr* e) {
  return e->kind == ExprKind::kIdentifier || e->kind == ExprKind::kSelect ||
         e->kind == ExprKind::kMemberAccess;
}

struct SystemCallDestination {
  std::string_view callee;
  size_t index;
  bool (*fits)(const Expr*);
  std::string_view rule;
  Subclause subclause;
};

constexpr SystemCallDestination kSystemCallDestinations[] = {
    {"$cast", 0, HasLvalueForm, "the destination of $cast must be a variable",
     Subclause("6.24.2")},
    {"$fgets", 0, IsWrittenAsAVariable,
     "the destination of $fgets must be a variable", Subclause("21.3.4")},
    {"$fread", 0, IsWrittenAsAVariable,
     "the destination of $fread must be a variable or a memory",
     Subclause("21.3.4")},
    {"$ferror", 1, IsWrittenAsAVariable,
     "$ferror takes a file descriptor and a variable for the description",
     Subclause("21.3.7")},
    {"$value$plusargs", 1, IsWrittenAsAVariable,
     "the second argument of $value$plusargs must be a variable",
     Subclause("21.6")},
};

bool MayBeEmpty(const SystemCallForm& form, size_t index) {
  if (form.callee == "$fread") return index == kFreadStart;
  if (form.callee == "$sdf_annotate") return index > 0;
  const bool kListFollows =
      form.callee.starts_with("$swrite") || form.callee.starts_with("$sformat");
  return kListFollows && index >= form.least;
}

bool LeavesARequiredArgumentEmpty(const SystemCallForm& form,
                                  const Expr& call) {
  for (size_t i = 0; i < call.args.size(); ++i) {
    if (call.args[i] == nullptr && !MayBeEmpty(form, i)) return true;
  }
  return false;
}

bool HasAnEmptyListItMayNot(const Expr& call) {
  return call.has_arg_list && call.args.empty() &&
         std::ranges::contains(kNeverWithAnEmptyList, call.callee);
}

bool IsASystemCallOfAnotherShape(const Expr& call) {
  return call.callee == "$system" &&
         (!call.has_arg_list ||
          std::ranges::any_of(call.args, [](const Expr* arg) {
            return arg->kind != ExprKind::kStringLiteral;
          }));
}

void CheckDumpvarsList(const Expr& call, DiagEngine& diag) {
  if (call.callee != "$dumpvars") return;
  for (size_t i = 1; i < call.args.size(); ++i) {
    if (IsWrittenAsAVariable(call.args[i])) continue;
    diag.Error(call.range.start,
               "$dumpvars names only modules and variables after its level",
               Subclause("21.7.1.2"));
    return;
  }
}

}  // namespace

void CheckSystemCallArguments(const Expr& call, DiagEngine& diag) {
  const auto* form =
      std::ranges::find(kSystemCallForms, call.callee, &SystemCallForm::callee);
  if (form == std::end(kSystemCallForms)) return;
  if (call.args.size() < form->least || call.args.size() > form->most ||
      call.sampled_clock != nullptr || HasAnEmptyListItMayNot(call) ||
      LeavesARequiredArgumentEmpty(*form, call) ||
      IsASystemCallOfAnotherShape(call)) {
    diag.Error(call.range.start, std::string(form->form), form->subclause);
    return;
  }
  CheckDumpvarsList(call, diag);
  const auto* written = std::ranges::find(kSystemCallDestinations, call.callee,
                                          &SystemCallDestination::callee);
  if (written == std::end(kSystemCallDestinations)) return;
  if (written->fits(call.args[written->index])) return;
  diag.Error(call.range.start, std::string(written->rule), written->subclause);
}

}  // namespace delta
