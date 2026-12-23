#include "simulator/statement_assign_stream_property.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/packed_range.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/dyn_struct_member.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_class_element_queue.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/eval_string.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/stream_members.h"
#include "simulator/stream_operand.h"
#include "simulator/stream_values.h"
#include "simulator/struct_string_member.h"
#include "simulator/variable.h"

namespace delta {

namespace {

struct UnpackEnv {
  SimContext& ctx;
  Arena& arena;
};

struct ValueSlot {
  std::function<Logic4Vec()> read;
  std::function<void(const Logic4Vec&)> write;
};

struct UnpackItem {
  std::string_view name = {};
  Expr* with = nullptr;
};

using QueueStore = std::function<void(const QueueObject&)>;

using ArrayStore = std::function<void(const std::vector<Logic4Vec>&)>;

const Expr* RootOfSelects(const Expr* e) {
  while (e->kind == ExprKind::kSelect) e = e->base;
  return e;
}

std::string_view LastNameOf(const Expr* target) {
  const Expr* root = RootOfSelects(target);
  if (root->kind == ExprKind::kMemberAccess) root = root->rhs;
  return root->kind == ExprKind::kIdentifier ? root->text : std::string_view{};
}

const ClassTypeInfo::PropertyInfo* BareProperty(const Expr* e,
                                                SimContext& ctx) {
  if (e->kind != ExprKind::kIdentifier) return nullptr;
  const ClassTypeInfo* cls = BareNamePropertyClass(e, ctx);
  return cls != nullptr ? cls->FindProperty(e->text) : nullptr;
}

bool StoredOutsideItsBits(const StructFieldInfo& field) {
  return field.is_dynamic || field.is_assoc ||
         field.type_kind == DataTypeKind::kString;
}

bool StreamsUnlikeItsBits(const StructTypeInfo* layout, SimContext& ctx) {
  if (layout == nullptr) return false;
  uint32_t width = 0;
  for (const StreamedPiece& piece : StreamedPieces(*layout, ctx)) {
    if (piece.kind.handles || piece.kind.skipped ||
        StoredOutsideItsBits(*piece.field))
      return true;
    width += piece.width;
  }
  return width != layout->total_width;
}

ArrayInfo ShapeOf(const ClassArrayRef& ref) {
  ArrayInfo shape = ClassArrayShape(ref);
  shape.is_descending = ClassArrayDimensionDescends(ref);
  const std::vector<uint32_t>& sizes = ref.prop->dim_sizes;
  for (size_t d = ref.dim; ref.dim + 1 < sizes.size() && d < sizes.size();
       ++d) {
    shape.dim_sizes.push_back(sizes[d]);
    shape.dim_los.push_back(ref.prop->dim_los[d]);
    shape.dim_descending.push_back(ref.prop->dim_descending[d]);
  }
  return shape;
}

ArrayInfo ShapeOfMember(const PackedRange& dim, uint32_t elem_width) {
  ArrayInfo shape;
  shape.lo = static_cast<uint32_t>(dim.LowIndex());
  shape.size = static_cast<uint32_t>(dim.HighIndex() - dim.LowIndex() + 1);
  shape.elem_width = elem_width;
  shape.is_descending = dim.left > dim.right;
  return shape;
}

Logic4Vec JoinedFromLeft(const std::vector<Logic4Vec>& leaves,
                         uint32_t elem_width, Arena& arena) {
  const auto kCount = static_cast<uint32_t>(leaves.size());
  Logic4Vec joined = MakeLogic4Vec(arena, kCount * elem_width);
  for (uint32_t k = 0; k < kCount; ++k) {
    DepositBitField(joined, (kCount - 1 - k) * elem_width, leaves[k],
                    elem_width);
  }
  return joined;
}

void ReplaceElements(QueueObject& queue, const QueueObject& filled) {
  queue.elements = filled.elements;
  queue.AssignFreshIds();
  ++queue.generation;
}

ValueSlot SlotOfVariable(Variable* var) {
  return {.read = [var] { return var->value; },
          .write =
              [var](const Logic4Vec& value) {
                if (var->is_forced) return;
                var->value = value;
                var->NotifyWatchers();
              }};
}

ValueSlot SlotOfMember(const ObjectMember& member, UnpackEnv env) {
  return {.read =
              [member, env] {
                return member.obj.GetPropertyForType(member.prop.name,
                                                     &member.level, env.arena);
              },
          .write =
              [member, env](const Logic4Vec& value) {
                const std::string_view kName = member.prop.name;
                member.obj.SetPropertyForType(
                    kName, &member.level,
                    CoerceToObjectProperty(&member.obj, &member.level, kName,
                                           value, env.arena));
                env.ctx.NotifyClassHandleWatchers(member.obj.handle);
              }};
}

std::vector<Logic4Vec> LeavesOf(const ClassArrayRef& ref, UnpackEnv env) {
  std::vector<Logic4Vec> leaves;
  CollectClassArrayLeaves(ref, env.ctx, env.arena, leaves);
  return leaves;
}

ValueSlot SlotOfLeaf(const ClassArrayRef& ref, size_t k, UnpackEnv env) {
  return {.read = [ref, k, env] { return LeavesOf(ref, env)[k]; },
          .write =
              [ref, k, env](const Logic4Vec& value) {
                std::vector<Logic4Vec> leaves = LeavesOf(ref, env);
                leaves[k] = value;
                StoreClassArrayLeafValues(ref, leaves, env.ctx, env.arena);
              }};
}

ValueSlot SlotOfPart(const ValueSlot& holder, uint32_t offset, uint32_t width,
                     UnpackEnv env) {
  return {.read =
              [holder, offset, width, env] {
                return ExtractBitField(env.arena, holder.read(), offset, width);
              },
          .write =
              [holder, offset, width, env](const Logic4Vec& value) {
                Logic4Vec held = OwnRhsWords(holder.read(), env.arena);
                DepositBitField(held, offset, value, width);
                holder.write(held);
              }};
}

ValueSlot SlotOfPiece(const StreamedPiece& piece, const ValueSlot& holder,
                      UnpackEnv env) {
  const ValueSlot kPart =
      SlotOfPart(holder, piece.bit_offset, piece.width, env);
  return {.read = kPart.read,
          .write = [piece, kPart, env](const Logic4Vec& value) {
            Logic4Vec bits = OwnRhsWords(value, env.arena);
            if (MemberIsTwoState(*piece.field, env.ctx)) CoerceTo2State(bits);
            kPart.write(bits);
          }};
}

ValueSlot SlotOfText(const ValueSlot& handle, UnpackEnv env) {
  return {.read = [handle,
                   env] { return StringMemberText(handle.read(), env.arena); },
          .write =
              [handle, env](const Logic4Vec& text) {
                handle.write(StringMemberHandle(text, env.arena));
              }};
}

ValueSlot SlotOfTarget(const Expr* target, UnpackEnv env) {
  return {
      .read = [target, env] { return EvalExpr(target, env.ctx, env.arena); },
      .write =
          [target, env](const Logic4Vec& value) {
            if (target->kind == ExprKind::kIdentifier) {
              WriteResolvedField(
                  ResolveBarePropertyTarget(target->text, env.ctx), value,
                  env.ctx, env.arena);
            } else if (target->kind == ExprKind::kMemberAccess) {
              WriteStructField(target, value, env.ctx);
            } else {
              PerformBlockingAssign(target, value, env.ctx, env.arena);
            }
          }};
}

void AnnounceArrayChange(const ClassArrayRef& ref, SimContext& ctx) {
  if (ref.static_owner != nullptr) {
    ref.static_owner->NotifyStaticWatchers();
  } else {
    ctx.NotifyClassHandleWatchers(ref.obj->handle);
  }
}

class UnpackTargets {
 public:
  UnpackTargets(const Expr* target, std::string_view name, UnpackEnv env,
                UnpackPlan& plan)
      : target_(target), name_(name), env_(env), plan_(plan) {}

  void Add();

 private:
  std::string_view Kept(const std::string& text) {
    return {env_.arena.AllocString(text.data(), text.size()), text.size()};
  }

  std::string_view StandIn(const UnpackItem& item,
                           std::function<void()> write_back);
  std::string_view NextName() {
    return Kept("$stream_property_" + std::to_string(plan_.steps.size()));
  }

  void AddObjects(const std::vector<Logic4Vec>& handles);
  void AddObject(ClassObject& obj);
  void AddMember(const ObjectMember& member);

  bool AddProperty(const StructTypeInfo* layout, const UnpackItem& item);
  bool AddVariable(const StructTypeInfo* layout, const UnpackItem& item);
  bool AddVariableArray(const ArrayInfo& info, const StructTypeInfo* layout,
                        const UnpackItem& item);
  void AddLeaf(Variable* var, const StructTypeInfo* layout);
  bool AddElement(const StructTypeInfo* layout, const UnpackItem& item);

  void AddQueue(const QueueObject& held, const UnpackItem& item,
                const QueueStore& store);
  void AddClassArray(const ClassArrayRef& ref, const StructTypeInfo* layout,
                     const UnpackItem& item);
  void AddElementQueues(const ClassArrayRef& ref);
  void AddFixedArray(const ArrayInfo& shape, const std::vector<Logic4Vec>& held,
                     const UnpackItem& item, const ArrayStore& store);
  bool AddMemberArray(const UnpackItem& item);
  void AddText(const ValueSlot& slot);
  void AddValue(const ValueSlot& slot, uint32_t width,
                const StructTypeInfo* layout, const UnpackItem& item);
  void AddStructure(const StructTypeInfo& layout, const ValueSlot& slot);
  void AddPiece(const StreamedPiece& piece, const ValueSlot& holder);

  const Expr* target_;
  std::string_view name_;
  UnpackEnv env_;
  UnpackPlan& plan_;
  std::vector<const ClassObject*> open_;
};

std::string_view UnpackTargets::StandIn(const UnpackItem& item,
                                        std::function<void()> write_back) {
  auto* id = env_.arena.Create<Expr>();
  id->kind = ExprKind::kIdentifier;
  id->text = NextName();
  id->range = target_->range;
  id->stream_range = item.with;
  plan_.steps.push_back({.target = id, .write_back = std::move(write_back)});
  return id->text;
}

void UnpackTargets::AddQueue(const QueueObject& held, const UnpackItem& item,
                             const QueueStore& store) {
  QueueObject* local = env_.ctx.CreateQueue(NextName(), held.elem_width,
                                            held.max_size, held.is_4state);
  local->element_kind = held.element_kind;
  local->elements = held.elements;
  local->AssignFreshIds();
  StandIn(item, [store, local] { store(*local); });
  if (item.with != nullptr) plan_.written.push_back(item.name);
}

void UnpackTargets::AddFixedArray(const ArrayInfo& shape,
                                  const std::vector<Logic4Vec>& held,
                                  const UnpackItem& item,
                                  const ArrayStore& store) {
  const std::string kName(NextName());
  std::vector<const Variable*> locals;
  for (uint32_t k = 0; k < held.size(); ++k) {
    Variable* local = env_.ctx.CreateLocalVariable(
        Kept(kName + ArrayElementSuffixAt(shape, k)), shape.elem_width);
    local->value = ResizeToWidth(held[k], shape.elem_width, env_.arena);
    locals.push_back(local);
  }
  const std::string_view kPlaced = StandIn(item, [store, locals, env = env_] {
    std::vector<Logic4Vec> values;
    values.reserve(locals.size());
    for (const Variable* local : locals)
      values.push_back(OwnRhsWords(local->value, env.arena));
    store(values);
  });
  env_.ctx.RegisterArrayInScope(kPlaced, shape);
  plan_.written.push_back(item.name);
}

bool UnpackTargets::AddMemberArray(const UnpackItem& item) {
  size_t depth = 0;
  const StructFieldInfo* field = MemberArrayOperand(target_, env_.ctx, depth);
  std::vector<Logic4Vec> held;
  if (!CollectMemberArrayLeaves(target_, env_.ctx, env_.arena, held))
    return false;
  const uint32_t kWidth = held.front().width;
  AddFixedArray(ShapeOfMember(field->elem_dims[depth], kWidth), held, item,
                [slot = SlotOfTarget(target_, env_), kWidth,
                 env = env_](const std::vector<Logic4Vec>& leaves) {
                  slot.write(JoinedFromLeft(leaves, kWidth, env.arena));
                });
  return true;
}

void UnpackTargets::AddElementQueues(const ClassArrayRef& ref) {
  for (QueueObject* queue :
       ClassElementQueues(ref, ClassElementQueueInfo(ref), env_.arena)) {
    AddQueue(*queue, {}, [ref, queue, env = env_](const QueueObject& filled) {
      ReplaceElements(*queue, filled);
      AnnounceArrayChange(ref, env.ctx);
    });
  }
}

void UnpackTargets::AddClassArray(const ClassArrayRef& ref,
                                  const StructTypeInfo* layout,
                                  const UnpackItem& item) {
  if (ref.prop->element_queue != nullptr) {
    AddElementQueues(ref);
    return;
  }
  std::vector<Logic4Vec> held = LeavesOf(ref, env_);
  if (ref.prop->is_dynamic) {
    QueueObject elements;
    elements.elem_width = ref.prop->width;
    elements.is_4state = ref.prop->is_4state;
    elements.element_kind = PropertyElementKind(*ref.prop);
    elements.elements = std::move(held);
    AddQueue(elements, item, [ref, env = env_](const QueueObject& filled) {
      StoreClassArrayLeafValues(ref, filled.elements, env.ctx, env.arena);
    });
    return;
  }
  const bool kPieces = StreamsUnlikeItsBits(layout, env_.ctx);
  if (item.with != nullptr || (!ref.prop->is_string && !kPieces)) {
    AddFixedArray(ShapeOf(ref), held, item,
                  [ref, env = env_](const std::vector<Logic4Vec>& leaves) {
                    StoreClassArrayLeafValues(ref, leaves, env.ctx, env.arena);
                  });
    return;
  }
  plan_.written.push_back(item.name);
  for (size_t k = 0; k < held.size(); ++k) {
    const ValueSlot kLeaf = SlotOfLeaf(ref, k, env_);
    if (ref.prop->is_string) {
      AddText(kLeaf);
    } else {
      AddStructure(*layout, kLeaf);
    }
  }
}

void UnpackTargets::AddText(const ValueSlot& slot) {
  QueueObject bytes;
  bytes.elem_width = 8;
  bytes.is_4state = false;
  for (const char kChar : Logic4VecToString(slot.read())) {
    bytes.elements.push_back(
        MakeLogic4VecVal(env_.arena, 8, static_cast<unsigned char>(kChar)));
  }
  AddQueue(bytes, {}, [slot, env = env_](const QueueObject& filled) {
    std::string text;
    for (const Logic4Vec& byte : filled.elements) {
      const char kChar = static_cast<char>(byte.ToUint64());
      if (kChar != '\0') text.push_back(kChar);
    }
    Logic4Vec value = StringToLogic4Vec(env.arena, text);
    value.is_string = true;
    slot.write(value);
  });
}

void UnpackTargets::AddValue(const ValueSlot& slot, uint32_t width,
                             const StructTypeInfo* layout,
                             const UnpackItem& item) {
  plan_.written.push_back(item.name);
  if (StreamsUnlikeItsBits(layout, env_.ctx)) {
    AddStructure(*layout, slot);
    return;
  }
  Variable* local = env_.ctx.CreateLocalVariable(NextName(), width);
  local->value = ResizeToWidth(slot.read(), width, env_.arena);
  StandIn(item, [slot, local, env = env_] {
    slot.write(OwnRhsWords(local->value, env.arena));
  });
}

void UnpackTargets::AddStructure(const StructTypeInfo& layout,
                                 const ValueSlot& slot) {
  for (const StreamedPiece& piece : StreamedPieces(layout, env_.ctx))
    AddPiece(piece, slot);
}

void UnpackTargets::AddPiece(const StreamedPiece& piece,
                             const ValueSlot& holder) {
  const StructFieldInfo& field = *piece.field;
  const ValueSlot kPiece = SlotOfPiece(piece, holder, env_);
  if (piece.kind.skipped) {
    plan_.skips_a_value = true;
    return;
  }
  if (piece.kind.handles) {
    AddObjects(PieceValues(piece, kPiece.read(), env_.ctx));
  } else if (field.is_assoc) {
    plan_.names_an_assoc = true;
  } else if (field.is_dynamic) {
    const QueueObject* held = DynMemberQueue(kPiece.read(), env_.ctx);
    if (held == nullptr) held = DynMemberEmpty(field, env_.ctx);
    AddQueue(*held, {}, [piece, holder, env = env_](const QueueObject& filled) {
      Logic4Vec whole = OwnRhsWords(holder.read(), env.arena);
      ReplaceElements(
          *DynMemberForWrite(whole, piece.bit_offset, *piece.field, env.ctx),
          filled);
      holder.write(whole);
    });
  } else if (field.type_kind == DataTypeKind::kString) {
    AddText(SlotOfText(kPiece, env_));
  } else {
    AddValue(kPiece, piece.width, nullptr,
             {.name = field.name, .with = nullptr});
  }
}

void UnpackTargets::AddObjects(const std::vector<Logic4Vec>& handles) {
  for (const Logic4Vec& handle : handles) {
    ClassObject* obj = env_.ctx.GetClassObject(handle.ToUint64());
    if (obj != nullptr) AddObject(*obj);
  }
}

void UnpackTargets::AddObject(ClassObject& obj) {
  if (std::find(open_.begin(), open_.end(), &obj) != open_.end()) {
    plan_.holds_cycle = true;
    return;
  }
  open_.push_back(&obj);
  for (const ObjectMember& member : DataMembersOf(obj)) AddMember(member);
  open_.pop_back();
}

void UnpackTargets::AddMember(const ObjectMember& member) {
  ClassObject& obj = member.obj;
  const ClassTypeInfo::PropertyInfo& prop = *obj.BoundProperty(&member.prop);
  const StreamedKind kKind = KindOfMember(member, env_.ctx);
  if (kKind.skipped) {
    plan_.skips_a_value = true;
    return;
  }
  const UnpackItem kItem{.name = prop.name, .with = nullptr};
  if (kKind.handles) {
    AddObjects(MemberValues(member, env_.ctx));
  } else if (QueueObject* held =
                 ClassQueueProperty(&obj, &member.level, prop.name, env_.ctx)) {
    AddQueue(*held, kItem, [&obj, held, env = env_](const QueueObject& filled) {
      ReplaceElements(*held, filled);
      env.ctx.NotifyClassHandleWatchers(obj.handle);
    });
  } else if (ClassAssocProperty(&obj, &member.level, prop.name, env_.ctx) !=
             nullptr) {
    plan_.names_an_assoc = true;
  } else if (prop.IsArray() || prop.dim_sizes.size() >= 2) {
    AddClassArray(ClassArrayOfObject(&obj, &member.level, &member.prop),
                  kKind.layout, kItem);
  } else if (prop.is_string) {
    AddText(SlotOfMember(member, env_));
  } else {
    const ValueSlot kSlot = SlotOfMember(member, env_);
    AddValue(kSlot, prop.width_is_declared ? prop.width : kSlot.read().width,
             kKind.layout, kItem);
  }
}

bool UnpackTargets::AddElement(const StructTypeInfo* layout,
                               const UnpackItem& item) {
  const ValueSlot kSlot = SlotOfTarget(target_, env_);
  const Logic4Vec kHeld = kSlot.read();
  if (kHeld.is_real) {
    plan_.skips_a_value = true;
    return true;
  }
  if (kHeld.is_string || NamesAString(target_, env_.ctx)) {
    AddText(kSlot);
    return true;
  }
  uint32_t width = kHeld.width;
  if (const auto* prop = BareProperty(target_, env_.ctx)) {
    width = prop->width_is_declared ? prop->width : kHeld.width;
  } else if (target_->kind == ExprKind::kMemberAccess) {
    width = FieldLhsWidth(target_, env_.ctx);
  }
  if (width == 0) return false;
  if (!StreamsUnlikeItsBits(layout, env_.ctx)) {
    AddValue(kSlot, width, nullptr, item);
    return true;
  }
  plan_.written.push_back(item.name);
  const uint32_t kEach = layout->total_width;
  for (uint32_t end = width; end >= kEach; end -= kEach)
    AddStructure(*layout, SlotOfPart(kSlot, end - kEach, kEach, env_));
  return true;
}

bool UnpackTargets::AddProperty(const StructTypeInfo* layout,
                                const UnpackItem& item) {
  ClassObject* owner = nullptr;
  if (QueueObject* queue =
          FindWrittenQueueOfBase(target_, env_.ctx, env_.arena, &owner)) {
    AddQueue(*queue, item,
             [queue, target = target_, owner,
              env = env_](const QueueObject& filled) {
               ReplaceElements(*queue, filled);
               AnnounceQueueChange(target, owner, env.ctx);
             });
    return true;
  }
  if (FindAssocArrayOfBase(target_, env_.ctx, env_.arena) != nullptr) {
    plan_.names_an_assoc = true;
    return true;
  }
  ClassArrayRef ref;
  if (ResolveClassArray(target_, env_.ctx, env_.arena, ref)) {
    AddClassArray(ref, layout, item);
    return true;
  }
  return (item.with != nullptr && AddMemberArray(item)) ||
         AddElement(layout, item);
}

bool UnpackTargets::AddVariableArray(const ArrayInfo& info,
                                     const StructTypeInfo* layout,
                                     const UnpackItem& item) {
  const std::string kName(target_->text);
  if (item.with != nullptr || (!HoldsDynamicItems(kName, info, env_.ctx) &&
                               !StreamsUnlikeItsBits(layout, env_.ctx)))
    return false;
  plan_.written.push_back(item.name);
  const uint32_t kCount = ArrayElementCount(info);
  for (uint32_t k = 0; k < kCount; ++k) {
    const std::string kElement = kName + ArrayElementSuffixAt(info, k);
    if (QueueObject* queue = env_.ctx.FindQueue(kElement)) {
      AddQueue(*queue, {}, [queue](const QueueObject& filled) {
        ReplaceElements(*queue, filled);
      });
    } else {
      AddLeaf(env_.ctx.FindVariable(kElement), layout);
    }
  }
  return true;
}

void UnpackTargets::AddLeaf(Variable* var, const StructTypeInfo* layout) {
  const ValueSlot kSlot = SlotOfVariable(var);
  if (var->is_string) {
    AddText(kSlot);
  } else {
    AddStructure(*layout, kSlot);
  }
}

bool UnpackTargets::AddVariable(const StructTypeInfo* layout,
                                const UnpackItem& item) {
  const ArrayInfo* info = env_.ctx.FindArrayInfo(target_->text);
  if (info != nullptr && !info->is_dynamic)
    return AddVariableArray(*info, layout, item);
  if (env_.ctx.FindQueue(target_->text) != nullptr) return false;
  if (env_.ctx.FindAssocArray(target_->text) != nullptr) {
    plan_.names_an_assoc = true;
    return true;
  }
  Variable* var = ResolveLhsVariable(target_, env_.ctx);
  if (var == nullptr) return AddElement(layout, item);
  if (var->is_string) {
    AddText(SlotOfVariable(var));
    return true;
  }
  if (!StreamsUnlikeItsBits(layout, env_.ctx)) return false;
  plan_.written.push_back(item.name);
  AddStructure(*layout, SlotOfVariable(var));
  return true;
}

void UnpackTargets::Add() {
  const StreamedKind kKind = StreamedKindOf(target_, env_.ctx);
  const UnpackItem kItem{.name = name_, .with = target_->stream_range};
  if (kKind.handles) {
    if (WithRangeLeavesArray(target_, env_.ctx)) plan_.leaves_an_array = true;
    AddObjects(StreamedValues(target_, kKind, env_.ctx));
    return;
  }
  const Expr* root = RootOfSelects(target_);
  bool added = false;
  if (root->kind == ExprKind::kMemberAccess ||
      BareProperty(root, env_.ctx) != nullptr) {
    added = AddProperty(kKind.layout, kItem);
  } else if (target_->kind == ExprKind::kIdentifier) {
    added = AddVariable(kKind.layout, kItem);
  } else if (target_->kind == ExprKind::kConcatenation ||
             StreamsUnlikeItsBits(kKind.layout, env_.ctx) ||
             EvalExpr(target_, env_.ctx, env_.arena).is_string) {
    added = AddElement(kKind.layout, kItem);
  }
  if (added) return;
  plan_.steps.push_back({.target = target_, .write_back = {}});
  if (target_->kind != ExprKind::kIdentifier || kItem.with != nullptr ||
      env_.ctx.FindQueue(target_->text) == nullptr) {
    plan_.written.push_back(kItem.name);
  }
}

}  // namespace

void PlanUnpackInto(const Expr* target, SimContext& ctx, Arena& arena,
                    UnpackPlan& plan) {
  UnpackTargets(OperandByItsStoredName(target, ctx), LastNameOf(target),
                {.ctx = ctx, .arena = arena}, plan)
      .Add();
}

}  // namespace delta
