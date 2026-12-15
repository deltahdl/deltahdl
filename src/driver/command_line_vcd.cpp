#include "driver/command_line_vcd.h"

#include <cerrno>
#include <string>
#include <string_view>
#include <system_error>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "simulator/sim_context.h"
#include "simulator/vcd_writer.h"

namespace delta {

void OpenCommandLineVcd(SimContext& ctx, std::string_view top,
                        const std::string& file) {
  ctx.Vcd().SetDumpFileName(file);
  ctx.Vcd().SetDumpFileLiteral("\"" + file + "\"");
  errno = 0;
  VcdWriter* writer = ctx.OpenVcdDump(top, false, VcdFileType::kFourState);
  if (writer == nullptr) {
    ctx.GetDiag().Error(SourceLoc::None(),
                        "cannot open VCD file '" + file +
                            "': " + std::generic_category().message(errno),
                        Subclause::None());
    return;
  }
  writer->SetFailureHandler(
      [&diag = ctx.GetDiag(), file](std::string_view failure) {
        diag.Error(SourceLoc::None(),
                   "VCD file '" + file + "' " + std::string(failure),
                   Subclause::None());
      });
}

}  // namespace delta
