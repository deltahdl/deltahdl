#include "common/system_functions.h"

#include <algorithm>
#include <iterator>
#include <string_view>

namespace delta {

bool IsStandardSystemFunction(std::string_view name) {
  static constexpr std::string_view kFunctions[] = {"$global_clock",
                                                    "$inferred_clock",
                                                    "$inferred_disable",
                                                    "$urandom",
                                                    "$urandom_range",
                                                    "$get_coverage",
                                                    "$realtime",
                                                    "$stime",
                                                    "$time",
                                                    "$timeunit",
                                                    "$timeprecision",
                                                    "$bitstoreal",
                                                    "$realtobits",
                                                    "$bitstoshortreal",
                                                    "$shortrealtobits",
                                                    "$itor",
                                                    "$rtoi",
                                                    "$signed",
                                                    "$unsigned",
                                                    "$bits",
                                                    "$isunbounded",
                                                    "$typename",
                                                    "$unpacked_dimensions",
                                                    "$dimensions",
                                                    "$left",
                                                    "$right",
                                                    "$low",
                                                    "$high",
                                                    "$increment",
                                                    "$size",
                                                    "$clog2",
                                                    "$ln",
                                                    "$log10",
                                                    "$exp",
                                                    "$sqrt",
                                                    "$pow",
                                                    "$floor",
                                                    "$ceil",
                                                    "$sin",
                                                    "$cos",
                                                    "$tan",
                                                    "$asin",
                                                    "$acos",
                                                    "$atan",
                                                    "$atan2",
                                                    "$hypot",
                                                    "$sinh",
                                                    "$cosh",
                                                    "$tanh",
                                                    "$asinh",
                                                    "$acosh",
                                                    "$atanh",
                                                    "$countbits",
                                                    "$countones",
                                                    "$onehot",
                                                    "$onehot0",
                                                    "$isunknown",
                                                    "$sampled",
                                                    "$rose",
                                                    "$fell",
                                                    "$stable",
                                                    "$changed",
                                                    "$past",
                                                    "$past_gclk",
                                                    "$rose_gclk",
                                                    "$fell_gclk",
                                                    "$stable_gclk",
                                                    "$changed_gclk",
                                                    "$future_gclk",
                                                    "$rising_gclk",
                                                    "$falling_gclk",
                                                    "$steady_gclk",
                                                    "$changing_gclk",
                                                    "$coverage_control",
                                                    "$coverage_get_max",
                                                    "$coverage_get",
                                                    "$coverage_merge",
                                                    "$coverage_save",
                                                    "$random",
                                                    "$dist_chi_square",
                                                    "$dist_erlang",
                                                    "$dist_exponential",
                                                    "$dist_normal",
                                                    "$dist_poisson",
                                                    "$dist_t",
                                                    "$dist_uniform",
                                                    "$q_full",
                                                    "$fopen",
                                                    "$fgetc",
                                                    "$ungetc",
                                                    "$fgets",
                                                    "$fscanf",
                                                    "$sscanf",
                                                    "$fread",
                                                    "$ftell",
                                                    "$fseek",
                                                    "$rewind",
                                                    "$feof",
                                                    "$ferror",
                                                    "$sformatf",
                                                    "$test$plusargs",
                                                    "$value$plusargs"};
  return std::ranges::any_of(kFunctions, [name](std::string_view function) {
    return function == name;
  });
}

bool TakesADataType(std::string_view name) {
  static constexpr std::string_view kFunctions[] = {
      "$bits", "$typename",  "$left", "$right",      "$low",
      "$high", "$increment", "$size", "$dimensions", "$unpacked_dimensions"};
  return std::ranges::find(kFunctions, name) != std::end(kFunctions);
}

bool DrawsARandomNumber(std::string_view name) {
  static constexpr std::string_view kFunctions[] = {"$random", "$urandom",
                                                    "$urandom_range"};
  return std::ranges::find(kFunctions, name) != std::end(kFunctions);
}

}  // namespace delta
