#include "elaborator/std_package.h"

#include <cstddef>
#include <optional>
#include <string_view>
#include <vector>

#include "parser/ast_type.h"

namespace delta {

const std::vector<StdPackageEntry>& StdPackageContents() {
  static const std::vector<StdPackageEntry> kContents{
      {StdPackageMember::kSemaphore, "semaphore", StdPackageMemberKind::kClass,
       "G.3"},
      {StdPackageMember::kMailbox, "mailbox", StdPackageMemberKind::kClass,
       "G.4"},
      {StdPackageMember::kRandomize, "randomize",
       StdPackageMemberKind::kFunction, "G.5"},
      {StdPackageMember::kProcess, "process", StdPackageMemberKind::kClass,
       "G.6"},
      {StdPackageMember::kWeakReference, "weak_reference",
       StdPackageMemberKind::kClass, "G.7"},
  };
  return kContents;
}

std::string_view StdPackageMemberName(StdPackageMember member) {
  for (const StdPackageEntry& entry : StdPackageContents()) {
    if (entry.member == member) return entry.name;
  }
  return {};
}

StdPackageMemberKind KindOfStdPackageMember(StdPackageMember member) {
  for (const StdPackageEntry& entry : StdPackageContents()) {
    if (entry.member == member) return entry.kind;
  }
  return StdPackageMemberKind::kClass;
}

std::optional<StdPackageMember> StdPackageMemberNamed(std::string_view name) {
  for (const StdPackageEntry& entry : StdPackageContents()) {
    if (entry.name == name) return entry.member;
  }
  return std::nullopt;
}

std::string_view PrototypeSubclauseOfStdPackageMember(StdPackageMember member) {
  for (const StdPackageEntry& entry : StdPackageContents()) {
    if (entry.member == member) return entry.prototype_subclause;
  }
  return {};
}

bool IsStdPackageSystemType(std::string_view name) {
  const std::optional<StdPackageMember> kMember = StdPackageMemberNamed(name);
  return kMember &&
         KindOfStdPackageMember(*kMember) == StdPackageMemberKind::kClass;
}

const std::vector<StdMethodPrototype>& SemaphorePrototype() {
  static const std::vector<StdMethodPrototype> kPrototype{
      {"new", StdMethodKind::kFunction, "", {{"keyCount", true}}},
      {"put", StdMethodKind::kFunction, "void", {{"keyCount", true}}},
      {"get", StdMethodKind::kTask, "void", {{"keyCount", true}}},
      {"try_get", StdMethodKind::kFunction, "int", {{"keyCount", true}}},
  };
  return kPrototype;
}

const std::vector<StdMethodPrototype>& MailboxPrototype() {
  static const std::vector<StdMethodPrototype> kPrototype{
      {"new", StdMethodKind::kFunction, "", {{"bound", true}}},
      {"num", StdMethodKind::kFunction, "int", {}},
      {"put", StdMethodKind::kTask, "void", {{"message"}}},
      {"try_put", StdMethodKind::kFunction, "int", {{"message"}}},
      {"get", StdMethodKind::kTask, "void", {{"message", false, true}}},
      {"try_get", StdMethodKind::kFunction, "int", {{"message", false, true}}},
      {"peek", StdMethodKind::kTask, "void", {{"message", false, true}}},
      {"try_peek", StdMethodKind::kFunction, "int", {{"message", false, true}}},
  };
  return kPrototype;
}

const std::vector<StdMethodPrototype>& ProcessPrototype() {
  static const std::vector<StdMethodPrototype> kPrototype{
      {"self", StdMethodKind::kFunction, "process", {}},
      {"status", StdMethodKind::kFunction, "state", {}},
      {"kill", StdMethodKind::kFunction, "void", {}},
      {"await", StdMethodKind::kTask, "void", {}},
      {"suspend", StdMethodKind::kFunction, "void", {}},
      {"resume", StdMethodKind::kFunction, "void", {}},
      {"srandom", StdMethodKind::kFunction, "void", {{"seed"}}},
      {"get_randstate", StdMethodKind::kFunction, "string", {}},
      {"set_randstate", StdMethodKind::kFunction, "void", {{"state"}}},
  };
  return kPrototype;
}

const std::vector<std::string_view>& ProcessStateEnumMembers() {
  static const std::vector<std::string_view> kMembers{
      "FINISHED", "RUNNING", "WAITING", "SUSPENDED", "KILLED"};
  return kMembers;
}

const DataType* StdClassEnumType(const DataType& named) {
  if (named.scope_name != "process" || named.type_name != "state")
    return nullptr;
  static const DataType kState = [] {
    DataType state;
    state.kind = DataTypeKind::kEnum;
    for (std::string_view name : ProcessStateEnumMembers()) {
      EnumMember member;
      member.name = name;
      state.enum_members.push_back(member);
    }
    return state;
  }();
  return &kState;
}

bool StdClassIsFinal(StdPackageMember member) {
  return member == StdPackageMember::kProcess;
}

bool StdClassHasConstructor(StdPackageMember member) {
  return StdMethodNamed(member, "new") != nullptr;
}

const std::vector<StdMethodPrototype>& WeakReferencePrototype() {
  static const std::vector<StdMethodPrototype> kPrototype{
      {"new", StdMethodKind::kFunction, "", {{"referent"}}},
      {"get", StdMethodKind::kFunction, "T", {}},
      {"clear", StdMethodKind::kFunction, "void", {}},
      {"get_id", StdMethodKind::kFunction, "longint", {{"obj"}}},
  };
  return kPrototype;
}

const std::vector<StdMethodPrototype>& StdClassPrototype(
    StdPackageMember member) {
  static const std::vector<StdMethodPrototype> kNone;
  switch (member) {
    case StdPackageMember::kSemaphore:
      return SemaphorePrototype();
    case StdPackageMember::kMailbox:
      return MailboxPrototype();
    case StdPackageMember::kProcess:
      return ProcessPrototype();
    case StdPackageMember::kWeakReference:
      return WeakReferencePrototype();
    case StdPackageMember::kRandomize:
      return kNone;
  }
  return kNone;
}

const StdMethodPrototype* StdMethodNamed(StdPackageMember member,
                                         std::string_view name) {
  for (const StdMethodPrototype& method : StdClassPrototype(member)) {
    if (method.name == name) return &method;
  }
  return nullptr;
}

std::size_t LeastActualsOf(const StdMethodPrototype& method) {
  std::size_t least = 0;
  for (const StdFormal& formal : method.formals) {
    if (!formal.has_default) ++least;
  }
  return least;
}

std::size_t MostActualsOf(const StdMethodPrototype& method) {
  return method.formals.size();
}

}  // namespace delta
