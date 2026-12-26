#include <cstdint>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "simulator/lowerer.h"
#include "simulator/lowerer_register.h"
#include "simulator/sim_context.h"
#include "simulator/variable.h"

namespace delta {

static void NameStorage(std::string_view key, std::string_view stored,
                        SimContext& ctx, Arena& arena) {
  ctx.AliasVariable(key, stored);
  AliasVariableKinds(key, stored, ctx, arena);
  ctx.AliasNet(key, stored);
  ctx.AliasSemaphore(key, stored);
  ctx.AliasMailbox(key, stored);
}

static void CreateLoopIndex(std::string_view key, int64_t value,
                            SimContext& ctx, Arena& arena) {
  Variable* var = ctx.CreateVariable(key, 32);
  var->value = MakeLogic4VecVal(arena, 32, static_cast<uint64_t>(value));
  var->is_signed = true;
  var->value.is_signed = true;
}

void Lowerer::RegisterGenBlockMembers(const RtlirModule* mod) {
  for (const RtlirGenBlockMember& member : mod->gen_block_members) {
    auto* key = arena_.Create<std::string>(inst_prefix_ +
                                           GenBlockName(member.gen_block_path) +
                                           "." + std::string(member.name));
    switch (member.kind) {
      case RtlirGenBlockMember::Kind::kStorage:
        NameStorage(*key,
                    *arena_.Create<std::string>(inst_prefix_ +
                                                std::string(member.storage)),
                    ctx_, arena_);
        break;
      case RtlirGenBlockMember::Kind::kParam:
        LowerParam(*mod, mod->params[member.param_index], *key);
        break;
      default:
        CreateLoopIndex(*key, member.index_value, ctx_, arena_);
        break;
    }
  }
}

}  // namespace delta
