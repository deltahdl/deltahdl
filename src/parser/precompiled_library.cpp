#include "parser/precompiled_library.h"

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <ios>
#include <iostream>
#include <istream>
#include <ostream>
#include <set>
#include <string>
#include <string_view>
#include <system_error>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/envelope_viewport.h"
#include "common/source_loc.h"
#include "common/source_mgr.h"
#include "common/types.h"
#include "lexer/lexer.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/parser.h"
#include "preprocessor/protect_license.h"

namespace delta {

namespace {

constexpr char kMagic[] = "DPLIB006";
constexpr std::streamsize kMagicLen = 8;

void WriteU32(std::ostream& os, uint32_t v) {
  unsigned char buf[4] = {
      static_cast<unsigned char>(v),
      static_cast<unsigned char>(v >> 8U),
      static_cast<unsigned char>(v >> 16U),
      static_cast<unsigned char>(v >> 24U),
  };
  os.write(reinterpret_cast<const char*>(buf), 4);
}

bool ReadU32(std::istream& is, uint32_t& v) {
  unsigned char buf[4];
  if (!is.read(reinterpret_cast<char*>(buf), 4)) return false;
  v = static_cast<uint32_t>(buf[0]) | (static_cast<uint32_t>(buf[1]) << 8U) |
      (static_cast<uint32_t>(buf[2]) << 16U) |
      (static_cast<uint32_t>(buf[3]) << 24U);
  return true;
}

bool ReadBytes(std::istream& is, std::string& out, uint32_t n) {
  out.resize(n);
  return static_cast<bool>(is.read(out.data(), n));
}

void WriteU8(std::ostream& os, uint8_t v) {
  os.write(reinterpret_cast<const char*>(&v), 1);
}

bool ReadU8(std::istream& is, uint8_t& v) {
  return static_cast<bool>(is.read(reinterpret_cast<char*>(&v), 1));
}

void WriteU64(std::ostream& os, uint64_t v) {
  WriteU32(os, static_cast<uint32_t>(v));
  WriteU32(os, static_cast<uint32_t>(v >> 32U));
}

bool ReadU64(std::istream& is, uint64_t& v) {
  uint32_t lo = 0;
  uint32_t hi = 0;
  if (!ReadU32(is, lo) || !ReadU32(is, hi)) return false;
  v = static_cast<uint64_t>(lo) | (static_cast<uint64_t>(hi) << 32U);
  return true;
}

void WriteString(std::ostream& os, std::string_view s) {
  WriteU32(os, static_cast<uint32_t>(s.size()));
  os.write(s.data(), static_cast<std::streamsize>(s.size()));
}

bool ReadString(std::istream& is, std::string& s) {
  uint32_t len = 0;
  return ReadU32(is, len) && ReadBytes(is, s, len);
}

void WriteModuleDirectives(std::ostream& os, const ModuleDirectives& d) {
  WriteString(os, d.module);
  WriteU64(os, d.decay_ticks);
  WriteU8(os, d.decay_infinite ? 1 : 0);
  WriteU32(os, d.strength);
  WriteU8(os, d.has_strength ? 1 : 0);
  WriteU8(os, static_cast<uint8_t>(d.delay_mode));
  WriteU8(os, d.has_timescale ? 1 : 0);
  WriteU8(os, static_cast<uint8_t>(d.timescale.unit));
  WriteU32(os, static_cast<uint32_t>(d.timescale.magnitude));
  WriteU8(os, static_cast<uint8_t>(d.timescale.precision));
  WriteU32(os, static_cast<uint32_t>(d.timescale.prec_magnitude));
  WriteU8(os, d.is_package ? 1 : 0);
  WriteU8(os, static_cast<uint8_t>(d.default_nettype));
  WriteU8(os, static_cast<uint8_t>(d.unconnected_drive));
  WriteU8(os, d.decay_is_real ? 1 : 0);
  WriteU64(os, std::bit_cast<uint64_t>(d.decay_real));
}

struct DirectiveBytes {
  uint8_t decay_infinite = 0;
  uint8_t has_strength = 0;
  uint8_t delay_mode = 0;
  uint8_t has_timescale = 0;
  uint8_t unit = 0;
  uint32_t magnitude = 0;
  uint8_t precision = 0;
  uint32_t prec_magnitude = 0;
  uint8_t is_package = 0;
  uint8_t default_nettype = 0;
  uint8_t unconnected_drive = 0;
  uint8_t decay_is_real = 0;
  uint64_t decay_real = 0;
};

bool ReadModuleDirectives(std::istream& is, ModuleDirectives& d) {
  DirectiveBytes b;
  bool read = ReadString(is, d.module) && ReadU64(is, d.decay_ticks) &&
              ReadU8(is, b.decay_infinite) && ReadU32(is, d.strength) &&
              ReadU8(is, b.has_strength) && ReadU8(is, b.delay_mode) &&
              ReadU8(is, b.has_timescale) && ReadU8(is, b.unit) &&
              ReadU32(is, b.magnitude) && ReadU8(is, b.precision) &&
              ReadU32(is, b.prec_magnitude) && ReadU8(is, b.is_package) &&
              ReadU8(is, b.default_nettype) &&
              ReadU8(is, b.unconnected_drive) && ReadU8(is, b.decay_is_real) &&
              ReadU64(is, b.decay_real);
  if (!read) return false;
  d.decay_infinite = b.decay_infinite != 0;
  d.has_strength = b.has_strength != 0;
  d.delay_mode = static_cast<DelayModeDirective>(b.delay_mode);
  d.has_timescale = b.has_timescale != 0;
  d.timescale.unit = static_cast<TimeUnit>(static_cast<int8_t>(b.unit));
  d.timescale.magnitude = static_cast<int>(b.magnitude);
  d.timescale.precision =
      static_cast<TimeUnit>(static_cast<int8_t>(b.precision));
  d.timescale.prec_magnitude = static_cast<int>(b.prec_magnitude);
  d.is_package = b.is_package != 0;
  d.default_nettype = static_cast<NetType>(b.default_nettype);
  d.unconnected_drive = static_cast<NetType>(b.unconnected_drive);
  d.decay_is_real = b.decay_is_real != 0;
  d.decay_real = std::bit_cast<double>(b.decay_real);
  return true;
}

void WriteRuntimeLicense(std::ostream& os, const ProtectLicense& license) {
  WriteString(os, license.library);
  WriteString(os, license.entry);
  WriteString(os, license.feature);
  WriteString(os, license.exit);
  WriteU8(os, license.has_exit ? 1 : 0);
  WriteU64(os, license.match);
  WriteU8(os, license.has_match ? 1 : 0);
}

bool ReadRuntimeLicense(std::istream& is, ProtectLicense& license) {
  uint8_t has_exit = 0;
  uint8_t has_match = 0;
  bool read = ReadString(is, license.library) &&
              ReadString(is, license.entry) &&
              ReadString(is, license.feature) && ReadString(is, license.exit) &&
              ReadU8(is, has_exit) && ReadU64(is, license.match) &&
              ReadU8(is, has_match);
  if (!read) return false;
  license.has_exit = has_exit != 0;
  license.has_match = has_match != 0;
  license.stated = true;
  return true;
}

void WriteViewport(std::ostream& os, const PrecompiledViewport& viewport) {
  WriteString(os, viewport.object);
  WriteString(os, viewport.access);
  WriteU32(os, viewport.line);
  WriteU32(os, viewport.first_line);
  WriteU32(os, viewport.last_line);
}

bool ReadViewport(std::istream& is, PrecompiledViewport& viewport) {
  return ReadString(is, viewport.object) && ReadString(is, viewport.access) &&
         ReadU32(is, viewport.line) && ReadU32(is, viewport.first_line) &&
         ReadU32(is, viewport.last_line);
}

void WriteDirectives(std::ostream& os, const PrecompiledDirectives& d) {
  WriteU32(os, static_cast<uint32_t>(d.modules.size()));
  for (const ModuleDirectives& m : d.modules) WriteModuleDirectives(os, m);
  WriteU32(os, static_cast<uint32_t>(d.cell_modules.size()));
  for (const std::string& name : d.cell_modules) WriteString(os, name);
  WriteU32(os, static_cast<uint32_t>(d.runtime_licenses.size()));
  for (const ProtectLicense& license : d.runtime_licenses) {
    WriteRuntimeLicense(os, license);
  }
  WriteU32(os, static_cast<uint32_t>(d.protected_lines.size()));
  for (uint32_t line : d.protected_lines) WriteU32(os, line);
  WriteU32(os, static_cast<uint32_t>(d.viewports.size()));
  for (const PrecompiledViewport& viewport : d.viewports) {
    WriteViewport(os, viewport);
  }
}

template <typename T, typename ReadOne>
bool ReadList(std::istream& is, std::vector<T>& out, ReadOne read_one) {
  uint32_t count = 0;
  if (!ReadU32(is, count)) return false;
  for (uint32_t i = 0; i < count; ++i) {
    T entry{};
    if (!read_one(is, entry)) return false;
    out.push_back(std::move(entry));
  }
  return true;
}

bool ReadDirectives(std::istream& is, PrecompiledDirectives& d) {
  return ReadList(is, d.modules, ReadModuleDirectives) &&
         ReadList(is, d.cell_modules, ReadString) &&
         ReadList(is, d.runtime_licenses, ReadRuntimeLicense) &&
         ReadList(is, d.protected_lines, ReadU32) &&
         ReadList(is, d.viewports, ReadViewport);
}

bool AppendRecord(std::string_view source, std::string_view library,
                  const std::filesystem::path& path, bool first,
                  const PrecompiledDirectives& directives) {
  std::ofstream os(path, std::ios::binary | std::ios::app);
  if (!os.good()) return false;
  PrecompiledLibrary::Write(os, source, library, directives, first);
  os.flush();
  return os.good();
}

std::error_code DiscardPartialRecord(const std::filesystem::path& path,
                                     std::uintmax_t previous_size) {
  std::error_code ec;
  if (previous_size == 0) {
    std::filesystem::remove(path, ec);
  } else {
    std::filesystem::resize_file(path, previous_size, ec);
  }
  return ec;
}

void TagCells(CompilationUnit& cu, std::string_view library, Arena& arena) {
  auto* buf = static_cast<char*>(arena.Allocate(library.size(), 1));
  std::copy_n(library.data(), library.size(), buf);
  std::string_view view{buf, library.size()};
  for (auto* m : cu.modules) m->library = view;
  for (auto* i : cu.interfaces) i->library = view;
  for (auto* p : cu.programs) p->library = view;
  for (auto* c : cu.checkers) c->library = view;
  for (auto* u : cu.udps) u->library = view;
  for (auto* p : cu.packages) p->library = view;
  for (auto* c : cu.configs) c->library = view;
}

struct Record {
  std::string library;
  std::string source;
  PrecompiledDirectives directives;
};

std::size_t LineCount(std::string_view source) {
  return static_cast<std::size_t>(std::ranges::count(source, '\n')) + 1;
}

bool AreLinesOf(const std::vector<uint32_t>& lines, std::string_view source) {
  const std::size_t kLast = LineCount(source);
  return std::ranges::all_of(
      lines, [kLast](uint32_t line) { return line >= 1 && line <= kLast; });
}

bool ReadRecord(std::istream& is, Record& record) {
  return ReadString(is, record.library) && ReadString(is, record.source) &&
         ReadDirectives(is, record.directives) &&
         AreLinesOf(record.directives.protected_lines, record.source);
}

bool EnvelopeOfCell(const EnvelopeViewport& viewport, const ModuleDecl& cell) {
  if (cell.range.start.file_id != viewport.region_source) return false;
  const uint32_t kStart = cell.range.start.line;
  if (kStart >= viewport.first_line && kStart <= viewport.last_line) {
    const std::string_view kObject = viewport.object;
    return kObject.substr(0, kObject.find('.')) == cell.name;
  }
  return kStart < viewport.first_line &&
         viewport.last_line <= cell.range.end.line;
}

void DropReplacedViewports(
    const CompilationUnit& target, std::string_view library,
    const std::unordered_set<std::string_view>& definitions,
    SourceManager& mgr) {
  std::vector<const ModuleDecl*> replaced;
  for (const auto* list :
       {&target.modules, &target.interfaces, &target.programs}) {
    for (const ModuleDecl* cell : *list) {
      if (cell->is_extern || cell->library != library) continue;
      if (definitions.contains(cell->name)) replaced.push_back(cell);
    }
  }
  if (replaced.empty()) return;
  mgr.DropViewports([&replaced](const EnvelopeViewport& viewport) {
    return std::ranges::any_of(replaced, [&viewport](const ModuleDecl* cell) {
      return EnvelopeOfCell(viewport, *cell);
    });
  });
}

template <typename Decl>
void DropCells(std::vector<Decl*>& cells, std::string_view library,
               const std::unordered_set<std::string_view>& names) {
  std::erase_if(cells, [&](const Decl* cell) {
    return cell->library == library && names.contains(cell->name);
  });
}

struct GivenNames {
  std::unordered_set<std::string_view> defined;
  std::unordered_set<std::string_view> declared_extern;
};

template <typename Decl>
void TakeNames(const std::vector<Decl*>& decls, GivenNames& names) {
  for (const Decl* decl : decls) {
    auto& given = decl->is_extern ? names.declared_extern : names.defined;
    given.insert(decl->name);
  }
}

template <typename Decl>
void DropRecompiled(std::vector<Decl*>& cells, std::string_view library,
                    const GivenNames& names) {
  std::set<std::pair<std::string_view, uint32_t>> replaced;
  for (const Decl* cell : cells) {
    if (cell->is_extern || cell->library != library) continue;
    if (!names.defined.contains(cell->name)) continue;
    replaced.emplace(cell->name, cell->range.start.file_id);
  }
  std::erase_if(cells, [&](const Decl* cell) {
    if (replaced.contains({cell->name, cell->range.start.file_id})) return true;
    return cell->is_extern && cell->library == library &&
           names.declared_extern.contains(cell->name);
  });
}

void ReplaceRecompiledCells(const PrecompiledLoad& into,
                            const CompilationUnit& cu,
                            std::string_view library) {
  GivenNames names;
  for (const auto* list :
       {&cu.modules, &cu.interfaces, &cu.programs, &cu.checkers}) {
    TakeNames(*list, names);
  }
  TakeNames(cu.udps, names);
  for (const auto* c : cu.configs) names.defined.insert(c->name);
  CompilationUnit& target = into.target;
  DropReplacedViewports(target, library, names.defined, into.mgr);
  for (auto* list : {&target.modules, &target.interfaces, &target.programs,
                     &target.checkers}) {
    DropRecompiled(*list, library, names);
  }
  DropRecompiled(target.udps, library, names);
  DropCells(target.configs, library, names.defined);
  std::unordered_set<std::string_view> packages;
  for (const auto* p : cu.packages) packages.insert(p->name);
  DropCells(target.packages, library, packages);
}

uint32_t RegisterRecordText(const std::filesystem::path& path, Record& record,
                            SourceManager& mgr) {
  const std::vector<uint32_t>& sealed = record.directives.protected_lines;
  if (sealed.empty())
    return mgr.AddFile(path.string(), std::move(record.source));
  const uint32_t kCopy = mgr.AddFile(path.string(), record.source);
  mgr.MarkProtected(kCopy);
  std::vector<OutputLineOrigin> origins(LineCount(record.source));
  for (uint32_t line : sealed) {
    origins[line - 1] = OutputLineOrigin{kCopy, line};
  }
  return mgr.AddPreprocessedFile(path.string(), std::move(record.source),
                                 std::move(origins));
}

void AddRecordViewports(const Record& record, uint32_t fid,
                        SourceManager& mgr) {
  for (const PrecompiledViewport& kept : record.directives.viewports) {
    EnvelopeViewport viewport;
    viewport.object = kept.object;
    viewport.access = kept.access;
    viewport.loc = SourceLoc{fid, kept.line, 1};
    viewport.region_source = fid;
    viewport.first_line = kept.first_line;
    viewport.last_line = kept.last_line;
    mgr.AddViewport(std::move(viewport));
  }
}

bool LoadRecord(const std::filesystem::path& path, Record& record,
                const PrecompiledLoad& into) {
  uint32_t fid = RegisterRecordText(path, record, into.mgr);
  AddRecordViewports(record, fid, into.mgr);
  Lexer lex(into.mgr.FileContent(fid), fid, into.diag,
            TextOrigin::kPreprocessorOutput);
  Parser parser(lex, into.arena, into.diag);
  auto* cu = parser.Parse();
  if (into.diag.HasErrors()) return false;

  MarkCellModules(cu, record.directives.cell_modules);
  ApplyModuleDirectives(cu, record.directives.modules);
  const std::string& library = record.library;
  TagCells(*cu, library, into.arena);
  ReplaceRecompiledCells(into, *cu, library);
  AppendCellDeclarations(into.target, *cu);
  for (ProtectLicense& license : record.directives.runtime_licenses) {
    into.runtime_licenses.push_back({std::move(license), SourceLoc::None()});
  }
  return true;
}

}  // namespace

bool PrecompiledLibrary::Save(std::string_view source, std::string_view library,
                              const std::filesystem::path& path,
                              const PrecompiledDirectives& directives) {
  std::error_code ec;
  std::uintmax_t held = std::filesystem::file_size(path, ec);
  if (ec == std::errc::no_such_file_or_directory) {
    held = 0;
  } else if (ec) {
    std::cerr << "error: cannot read the size of " << path.string() << ": "
              << ec.message() << "\n";
    return false;
  }

  if (AppendRecord(source, library, path, held == 0, directives)) return true;
  ec = DiscardPartialRecord(path, held);
  if (ec) {
    std::cerr << "error: cannot take a partial record out of " << path.string()
              << ": " << ec.message() << "\n";
  }
  return false;
}

void PrecompiledLibrary::Write(std::ostream& os, std::string_view source,
                               std::string_view library,
                               const PrecompiledDirectives& directives,
                               bool first) {
  if (first) os.write(kMagic, kMagicLen);
  WriteString(os, library);
  WriteString(os, source);
  WriteDirectives(os, directives);
}

bool PrecompiledLibrary::Load(std::istream& is,
                              const std::filesystem::path& path,
                              const PrecompiledLoad& into) {
  char magic[kMagicLen];
  if (!is.read(magic, kMagicLen)) return false;
  if (std::memcmp(magic, kMagic, kMagicLen) != 0) return false;
  while (is.peek() != EOF) {
    Record record;
    if (!ReadRecord(is, record)) return false;
    if (!LoadRecord(path, record, into)) return false;
  }
  return !is.bad();
}

}  // namespace delta
