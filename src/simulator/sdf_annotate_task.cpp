#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <memory>
#include <optional>
#include <ostream>
#include <sstream>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/eval_systask_internal.h"
#include "simulator/sdf_annotate_region.h"
#include "simulator/sdf_file_access.h"
#include "simulator/sdf_parser.h"
#include "simulator/sim_context.h"

namespace delta {

namespace {

constexpr std::string_view kBlanks = " \t\r\n\v\f";
constexpr std::string_view kDigits = "0123456789";
constexpr double kDefaultSdfUnit = 1e-9;

struct SdfAnnotateTaskArgs {
  std::string sdf_file;
  std::string region;
  std::string config_file;
  std::string log_file;
  std::string mtm_spec;
  std::string scale_factors;
  std::string scale_type;
};

struct SdfAnnotateSettings {
  SdfMtmKeyword mtm = SdfMtmKeyword::kToolControl;
  SdfScaleFactors factors;
  SdfScaleType scale_type = SdfScaleType::kFromMtm;
};

struct SdfConfigLine {
  std::string keyword;
  std::string value;
};

std::string_view Trimmed(std::string_view text, std::string_view dropped) {
  const std::size_t kFirst = text.find_first_not_of(dropped);
  if (kFirst == std::string_view::npos) return {};
  return text.substr(kFirst, text.find_last_not_of(dropped) - kFirst + 1);
}

std::size_t EndOfDigits(std::string_view text, std::size_t from) {
  return std::min(text.find_first_not_of(kDigits, from), text.size());
}

bool TakeSdfFactor(std::string_view& text, double& out) {
  text = Trimmed(text, kBlanks);
  const std::size_t kSign =
      std::min(text.find_first_not_of("+-"), std::size_t{1});
  std::size_t end = EndOfDigits(text, kSign);
  if (text.substr(end).starts_with('.')) end = EndOfDigits(text, end + 1);
  const std::string kNumber(text.substr(0, end));
  if (kNumber.find_first_of(kDigits) == std::string::npos) return false;
  out = std::strtod(kNumber.c_str(), nullptr);
  text = Trimmed(text.substr(end), kBlanks);
  return true;
}

double ExactMagnitude(uint64_t whole, double real) {
  return real > 0.0 ? real : static_cast<double>(whole);
}

uint64_t RoundToTicks(double scaled) {
  if (scaled <= 0.0) return 0;
  return static_cast<uint64_t>(std::floor(scaled + 0.5));
}

SdfDelayValue ScaledMember(SdfDelayValue value, SdfScaleType type) {
  switch (type) {
    case SdfScaleType::kFromMinimum:
      value.typ_val = value.max_val = value.min_val;
      value.typ_real = value.max_real = value.min_real;
      value.typ_negative = value.max_negative = value.min_negative;
      value.typ_empty = value.max_empty = value.min_empty;
      return value;
    case SdfScaleType::kFromTypical:
      value.min_val = value.max_val = value.typ_val;
      value.min_real = value.max_real = value.typ_real;
      value.min_negative = value.max_negative = value.typ_negative;
      value.min_empty = value.max_empty = value.typ_empty;
      return value;
    case SdfScaleType::kFromMaximum:
      value.min_val = value.typ_val = value.max_val;
      value.min_real = value.typ_real = value.max_real;
      value.min_negative = value.typ_negative = value.max_negative;
      value.min_empty = value.typ_empty = value.max_empty;
      return value;
    default:
      return value;
  }
}

void ScaleSdfValues(std::vector<SdfDelayValue>& values, SdfScaleType type,
                    const SdfScaleFactors& factors) {
  for (auto& value : values) value = ApplySdfScaling(value, type, factors);
}

void ScaleSdfDirections(std::vector<SdfIopathDirection>& directions,
                        SdfScaleType type, const SdfScaleFactors& factors) {
  for (auto& dir : directions) {
    dir.delay = ApplySdfScaling(dir.delay, type, factors);
    dir.reject = ApplySdfScaling(dir.reject, type, factors);
    dir.error = ApplySdfScaling(dir.error, type, factors);
  }
}

void ScaleSdfTimes(SdfCell& cell, SdfScaleType type,
                   const SdfScaleFactors& factors) {
  for (auto& io : cell.iopaths) {
    io.rise = ApplySdfScaling(io.rise, type, factors);
    io.fall = ApplySdfScaling(io.fall, type, factors);
    io.turnoff = ApplySdfScaling(io.turnoff, type, factors);
    ScaleSdfValues(io.values, type, factors);
    ScaleSdfDirections(io.directions, type, factors);
  }
  for (auto& tc : cell.timing_checks) {
    tc.limit = ApplySdfScaling(tc.limit, type, factors);
    tc.limit2 = ApplySdfScaling(tc.limit2, type, factors);
  }
  for (auto& ic : cell.interconnects) {
    ic.rise = ApplySdfScaling(ic.rise, type, factors);
    ic.fall = ApplySdfScaling(ic.fall, type, factors);
    ScaleSdfValues(ic.values, type, factors);
    ScaleSdfDirections(ic.directions, type, factors);
  }
  for (auto& pl : cell.pulse_limits) {
    if (pl.is_percent) continue;
    pl.reject = ApplySdfScaling(pl.reject, type, factors);
    pl.error = ApplySdfScaling(pl.error, type, factors);
  }
  for (auto& dev : cell.devices) {
    dev.rise = ApplySdfScaling(dev.rise, type, factors);
    dev.fall = ApplySdfScaling(dev.fall, type, factors);
    dev.turnoff = ApplySdfScaling(dev.turnoff, type, factors);
    ScaleSdfValues(dev.values, type, factors);
  }
}

void WriteSdfCellLogEntries(std::ostream& out, const SdfCell& cell) {
  const std::string kPrefix = cell.cell_type + "/" + cell.instance + ": ";
  for (const auto& io : cell.iopaths) {
    out << kPrefix << "IOPATH " << io.src_port << " -> " << io.dst_port
        << " rise=" << io.rise.typ_val << " fall=" << io.fall.typ_val << '\n';
  }
  for (const auto& ic : cell.interconnects) {
    out << kPrefix << "INTERCONNECT " << ic.src_port << " -> " << ic.dst_port
        << " rise=" << ic.rise.typ_val << " fall=" << ic.fall.typ_val << '\n';
  }
  for (const auto& pl : cell.pulse_limits) {
    out << kPrefix << "PATHPULSE " << pl.src_port << " -> " << pl.dst_port
        << " reject=" << pl.reject.typ_val << " error=" << pl.error.typ_val
        << '\n';
  }
  for (const auto& tc : cell.timing_checks) {
    out << kPrefix << "TIMINGCHECK " << tc.data_port << " ref=" << tc.ref_port
        << " limit=" << tc.limit.typ_val << '\n';
  }
  for (const auto& sp : cell.specparams) {
    out << kPrefix << "SPECPARAM " << sp.name << " value=" << sp.value.typ_val
        << '\n';
  }
  for (const auto& dev : cell.devices) {
    out << kPrefix << "DEVICE "
        << (dev.port_instance.empty() ? "*" : dev.port_instance)
        << " rise=" << dev.rise.typ_val << " fall=" << dev.fall.typ_val << '\n';
  }
}

SdfConfigLine SplitSdfConfigLine(std::string_view line) {
  for (std::string_view ending : {"#", "//", ";"}) {
    line = line.substr(0, line.find(ending));
  }
  line = Trimmed(line, kBlanks);
  const std::size_t kKeywordEnd =
      std::min(line.find_first_of(" \t="), line.size());
  return {std::string(line.substr(0, kKeywordEnd)),
          std::string(Trimmed(line.substr(kKeywordEnd), " \t=\""))};
}

SdfAnnotateConfig ReadSdfAnnotateConfig(const std::string& name,
                                        const SdfFileAccess& files,
                                        std::vector<std::string>& warnings) {
  if (name.empty()) return {};
  const std::optional<std::string> kText = files.read(name);
  if (!kText.has_value()) {
    warnings.push_back("SDF annotator: unable to read configuration file " +
                       name);
    return {};
  }
  return ParseSdfAnnotateConfig(*kText);
}

SdfAnnotateSettings ResolveSdfAnnotateSettings(
    const SdfAnnotateTaskArgs& args, const SdfAnnotateConfig& config,
    std::vector<std::string>& warnings) {
  SdfAnnotateSettings out;
  ParseSdfMtmKeyword(config.mtm_spec, out.mtm);
  if (!ParseSdfMtmKeyword(args.mtm_spec, out.mtm) && !args.mtm_spec.empty()) {
    warnings.push_back("SDF annotator: unknown mtm_spec " + args.mtm_spec);
  }
  ParseSdfScaleType(config.scale_type, out.scale_type);
  if (!ParseSdfScaleType(args.scale_type, out.scale_type) &&
      !args.scale_type.empty()) {
    warnings.push_back("SDF annotator: unknown scale_type " + args.scale_type);
  }
  ParseSdfScaleFactors(
      args.scale_factors.empty() ? config.scale_factors : args.scale_factors,
      out.factors);
  return out;
}

SdfMtm SdfMtmFromDelayMode(DelayMode mode) {
  switch (mode) {
    case DelayMode::kMin:
      return SdfMtm::kMinimum;
    case DelayMode::kMax:
      return SdfMtm::kMaximum;
    default:
      return SdfMtm::kTypical;
  }
}

SdfMtm ResolveSdfMtm(SdfMtmKeyword keyword, SdfMtm tool_default) {
  switch (keyword) {
    case SdfMtmKeyword::kMaximum:
      return SdfMtm::kMaximum;
    case SdfMtmKeyword::kMinimum:
      return SdfMtm::kMinimum;
    case SdfMtmKeyword::kTypical:
      return SdfMtm::kTypical;
    default:
      return tool_default;
  }
}

double SdfUnitInTicks(const SdfFile& file, TimeUnit precision) {
  const double kUnit =
      file.timescale_seconds > 0.0 ? file.timescale_seconds : kDefaultSdfUnit;
  return kUnit / std::pow(10.0, static_cast<int>(precision));
}

std::vector<std::string> RunSdfAnnotateTask(const SdfAnnotateTaskArgs& args,
                                            SimContext& ctx) {
  const SdfFileAccess& files = ctx.FileTables().sdf;
  const std::optional<std::string> kText = files.read(args.sdf_file);
  SdfFile file;
  if (!kText.has_value() || !ParseSdf(*kText, file)) {
    return {"SDF annotator: unable to read SDF file " + args.sdf_file};
  }
  PlaceSdfCells(file, args.region, ctx);

  std::vector<std::string> warnings;
  const SdfAnnotateConfig kConfig =
      ReadSdfAnnotateConfig(args.config_file, files, warnings);
  const SdfAnnotateSettings kSettings =
      ResolveSdfAnnotateSettings(args, kConfig, warnings);
  const SdfFile kScaled =
      ScaleSdfFile(file, kSettings.scale_type, kSettings.factors,
                   SdfUnitInTicks(file, ctx.GlobalPrecision()));
  const SdfMtm kMtm =
      ResolveSdfMtm(kSettings.mtm, SdfMtmFromDelayMode(ctx.GetDelayMode()));
  SdfAnnotationResult annotated =
      AnnotateSdfToManager(kScaled, ctx.AcquireSpecifyManager(), kMtm);
  for (auto& warning : annotated.warnings) {
    warnings.push_back(std::move(warning));
  }

  if (args.log_file.empty()) return warnings;
  const std::unique_ptr<std::ostream> kLog = files.open_log(args.log_file);
  if (kLog == nullptr) {
    warnings.push_back("SDF annotator: unable to write log file " +
                       args.log_file);
  } else {
    WriteSdfAnnotationLog(kScaled, *kLog);
  }
  return warnings;
}

std::string SdfAnnotateStringArg(const Expr* call, std::size_t index,
                                 SimContext& ctx, Arena& arena) {
  if (index >= call->args.size() || call->args[index] == nullptr) return {};
  return EvalStringArg(call->args[index], ctx, arena);
}

}  // namespace

bool ParseSdfScaleType(std::string_view text, SdfScaleType& out) {
  if (text == "FROM_MTM") {
    out = SdfScaleType::kFromMtm;
    return true;
  }
  if (text == "FROM_MAXIMUM") {
    out = SdfScaleType::kFromMaximum;
    return true;
  }
  if (text == "FROM_MINIMUM") {
    out = SdfScaleType::kFromMinimum;
    return true;
  }
  if (text == "FROM_TYPICAL") {
    out = SdfScaleType::kFromTypical;
    return true;
  }
  return false;
}

bool ParseSdfScaleFactors(std::string_view text, SdfScaleFactors& out) {
  out = SdfScaleFactors{};
  if (text.empty()) return true;
  double factor = 0.0;
  if (!TakeSdfFactor(text, factor)) return false;
  out.min_factor = out.typ_factor = out.max_factor = factor;
  if (!text.starts_with(':')) return true;
  text.remove_prefix(1);
  if (!TakeSdfFactor(text, factor)) return false;
  out.typ_factor = out.max_factor = factor;
  if (!text.starts_with(':')) return true;
  text.remove_prefix(1);
  if (!TakeSdfFactor(text, factor)) return false;
  out.max_factor = factor;
  return true;
}

SdfDelayValue ApplySdfScaling(SdfDelayValue value, SdfScaleType type,
                              const SdfScaleFactors& factors) {
  SdfDelayValue out = ScaledMember(value, type);
  out.min_real = ExactMagnitude(out.min_val, out.min_real) * factors.min_factor;
  out.typ_real = ExactMagnitude(out.typ_val, out.typ_real) * factors.typ_factor;
  out.max_real = ExactMagnitude(out.max_val, out.max_real) * factors.max_factor;
  out.min_val = RoundToTicks(out.min_real);
  out.typ_val = RoundToTicks(out.typ_real);
  out.max_val = RoundToTicks(out.max_real);
  return out;
}

SdfFile ScaleSdfFile(const SdfFile& file, SdfScaleType type,
                     const SdfScaleFactors& factors, double units) {
  SdfScaleFactors in_units = factors;
  in_units.min_factor *= units;
  in_units.typ_factor *= units;
  in_units.max_factor *= units;
  SdfFile out = file;
  for (auto& cell : out.cells) {
    ScaleSdfTimes(cell, type, in_units);
    for (auto& sp : cell.specparams) {
      sp.value = ApplySdfScaling(sp.value, type, factors);
    }
  }
  return out;
}

void WriteSdfAnnotationLog(const SdfFile& file, std::ostream& log) {
  for (const auto& cell : file.cells) WriteSdfCellLogEntries(log, cell);
}

SdfAnnotateConfig ParseSdfAnnotateConfig(const std::string& text) {
  SdfAnnotateConfig config;
  std::istringstream lines(text);
  std::string line;
  while (std::getline(lines, line)) {
    SdfConfigLine entry = SplitSdfConfigLine(line);
    if (entry.keyword == "MTM_SPEC") {
      config.mtm_spec = std::move(entry.value);
    } else if (entry.keyword == "SCALE_FACTORS") {
      config.scale_factors = std::move(entry.value);
    } else if (entry.keyword == "SCALE_TYPE") {
      config.scale_type = std::move(entry.value);
    }
  }
  return config;
}

void EvalSdfAnnotateTask(const Expr* call, SimContext& ctx, Arena& arena) {
  SdfAnnotateTaskArgs args;
  args.sdf_file = SdfAnnotateStringArg(call, 0, ctx, arena);
  if (args.sdf_file.empty()) {
    ctx.GetDiag().Error(call->range.start,
                        "$sdf_annotate requires an SDF file name",
                        Subclause("32.9"));
    return;
  }
  std::optional<std::string> region = SdfAnnotateRegion(*call, ctx, arena);
  if (!region.has_value()) {
    ctx.GetDiag().Error(
        call->args[1]->range.start,
        "module_instance operand of $sdf_annotate names no instance",
        Subclause("32.9"));
    return;
  }
  args.region = std::move(*region);
  args.config_file = SdfAnnotateStringArg(call, 2, ctx, arena);
  args.log_file = SdfAnnotateStringArg(call, 3, ctx, arena);
  args.mtm_spec = SdfAnnotateStringArg(call, 4, ctx, arena);
  args.scale_factors = SdfAnnotateStringArg(call, 5, ctx, arena);
  args.scale_type = SdfAnnotateStringArg(call, 6, ctx, arena);

  for (const auto& warning : RunSdfAnnotateTask(args, ctx)) {
    ctx.GetDiag().Warning(call->range.start, warning, Subclause("32.9"));
  }
}

}  // namespace delta
