#pragma once

#include <cstddef>
#include <cstdint>
#include <deque>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <span>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/source_loc.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

struct ClassDecl;
struct ClassMember;
struct CompilationUnit;
struct Expr;
struct Stmt;

struct RtlirModule;

struct InstancePoint;

struct NameScope;

struct HandleClass {
  const ClassDecl* cls = nullptr;
  std::string_view std_class = {};
  const NameScope* inside = nullptr;
};

struct PackedOver {
  const DataType* type;
  const NameScope* where;
  const PackedOver* inner;
};

struct UnpackedDimension {
  const Expr* size;
  const NameScope* where;
};

struct GivenSpecialization {
  const std::vector<DataType>* given;
  const NameScope* given_in;
  const NameScope* members;
  const GivenSpecialization* within;

  auto operator<=>(const GivenSpecialization&) const = default;
};

struct ScopedValue {
  DataTypeKind kind = DataTypeKind::kImplicit;
  std::size_t dims = 0;
  const std::vector<StructMember>* members = nullptr;
  const NameScope* where = nullptr;
  const ClassDecl* cls = nullptr;
  const NameScope* inside = nullptr;
  std::string_view index_method = {};
  std::vector<UnpackedDimension> unpacked = {};
  std::size_t packed = 0;
  const PackedOver* packed_over = nullptr;
  std::string_view std_class = {};
  std::string_view mode = {};
  const DataType* written = nullptr;
  const Expr* operand = nullptr;
  std::string_view type_name = {};
  const std::vector<DataType>* given = nullptr;
  const NameScope* given_in = nullptr;
  const RtlirModule* instance = nullptr;
  const GivenSpecialization* within = nullptr;
  bool overridable = false;
  HandleClass referent = {};
  const std::vector<InstancePoint>* builds = nullptr;
};

enum class SymbolKind : std::uint8_t {
  kOther,
  kData,
  kFunction,
  kType,
  kClass,
  kInstance,
  kValue,
  kNoData,
};

enum class ConstantKind : std::uint8_t {
  kNone,
  kParameter,
  kSpecparam,
  kEnumConstant
};

struct ValueSymbol {
  SymbolKind kind = SymbolKind::kOther;
  const DataType* type = nullptr;
  std::size_t dims = 0;
  const std::vector<Expr*>* written_dims = nullptr;
  const NameScope* where = nullptr;
  const ClassDecl* cls = nullptr;
  std::string_view module = {};
  ScopedValue value = {};
  std::string_view mode = {};
  ConstantKind constant = ConstantKind::kNone;
  const Expr* module_specparam = nullptr;
  const ModuleDecl* nested_module = nullptr;
  const ModuleItem* function = nullptr;
  const Expr* constant_value = nullptr;
  SourceLoc declared_at = {};
  bool is_variable = false;
  bool is_automatic = false;
  bool is_checker_formal = false;
  bool is_overridable = false;
  const ModuleItem* instance = nullptr;
};

struct MethodResult {
  bool is_method = false;
  ScopedValue value = {};
};

struct WildcardImport {
  std::string_view package;
  const NameScope* from;
};

struct NameScope {
  const NameScope* outer = nullptr;
  const ClassDecl* cls = nullptr;
  std::unordered_map<std::string_view, ValueSymbol> names = {};
  std::unordered_map<std::string_view, SourceLoc> typedefs_named_at = {};
  std::vector<WildcardImport> wildcards = {};
  std::vector<ImportItem> exports = {};
  const std::unordered_set<std::string_view>* referred_to = nullptr;
  const std::vector<ModuleItem*>* items = nullptr;
  const ModuleDecl* module = nullptr;
  std::string_view package = {};
  bool is_generate_block = false;
  bool is_bound = false;
  std::vector<const NameScope*> named_through = {};
  const NameScope* members = nullptr;
  const std::vector<std::string_view>* listed = nullptr;
  const ClassDecl* header_of = nullptr;
  const Stmt* statement = nullptr;
  const ModuleItem* owner = nullptr;
};

struct InstancePoint {
  const RtlirModule* mod = nullptr;
  const NameScope* scope = nullptr;
  const NameScope* site = nullptr;
  const InstancePoint* above = nullptr;
};

struct AppliedArguments {
  const std::vector<DataType>& given;
  const NameScope& where;
  bool names_prefix = false;
};

struct TypeParameter {
  std::string_view name;
  const DataType* default_type;
};

struct BoundValue {
  ScopedValue value;
  bool is_default;
};

struct BoundScope {
  const NameScope* generic = nullptr;
  const NameScope* outer = nullptr;
  std::deque<DataType> given = {};
  NameScope header = {};
  NameScope members = {};
  std::vector<BoundValue> values = {};
  std::size_t bound_before = 0;
};

struct OpenDefault {
  const DataType* type;
  const BoundScope* bound;
};

struct GenerateBlockScope {
  NameScope loop = {};
  NameScope block = {};
};

class BaseClassClimb {
 public:
  bool NeverEnds(const NameScope& at);

 private:
  const NameScope* start_ = nullptr;
  const NameScope* seen_ = nullptr;
  std::size_t steps_ = 0;
  std::size_t steps_until_next_ = 1;
};

const GivenSpecialization* NearestOf(const NameScope& place,
                                     const GivenSpecialization* within);

GivenSpecialization WrittenIn(const NameScope& members,
                              const ScopedValue& value);

class ValueScopes {
 public:
  explicit ValueScopes(const CompilationUnit& unit);

  const NameScope& Unit() const { return unit_scope_; }

  const NameScope& PackageScope(std::string_view name) const;

  const NameScope& ModuleScope(const ModuleDecl& decl) const;

  const NameScope& ClassScope(const ClassDecl& cls) const;

  const NameScope* ModuleNamed(std::string_view name) const;

  const ClassDecl* ClassNamed(std::string_view name,
                              const NameScope& scope) const;

  const ClassDecl* ClassDeclaredAs(const DataType& named,
                                   const NameScope& scope) const;

  bool NamesType(const DataType& named, const NameScope& scope) const;

  bool NamesNoType(const DataType& named, const NameScope& scope) const;

  const ModuleDecl* ModuleDeclared(std::string_view name,
                                   const NameScope& scope) const;

  void BindTypeParameters() { binds_ = true; }

  bool BindsTypeParameters() const { return binds_; }

  const NameScope* ClassDeclaredIn(const ClassDecl& cls,
                                   const NameScope& outer) const;

  const NameScope& InstanceScope(const ModuleDecl& decl,
                                 const ModuleItem* instance,
                                 const NameScope& from) const;

  const std::vector<const NameScope*>& Specializations() const {
    return specializations_;
  }

  const NameScope& OpenGenerateBlock(const std::vector<ModuleItem*>& items,
                                     std::string_view index,
                                     const NameScope& outer) const;

  void AddTop(const InstancePoint& top);

  void StandAt(const InstancePoint* point);

  bool LeftInstance() const { return left_instance_; }

  bool SawBlocks() const { return saw_blocks_; }

  NameScope& OpenLocals(const NameScope& outer);

  NameScope& OpenBlock(const Stmt& stmt, const NameScope& outer);

  NameScope& OpenSubroutine(const ModuleItem& item, const NameScope& outer);

  const NameScope& KeepLocals(NameScope& opened);

  void DeclareItems(const std::vector<ModuleItem*>& items,
                    NameScope& scope) const;

  void DeclareItem(const ModuleItem& item, NameScope& scope) const;

  void DeclareStmts(const std::vector<Stmt*>& stmts, NameScope& scope) const;

  ScopedValue ValueOf(const Expr& e, const NameScope& scope) const;

  ScopedValue ValueNamed(std::string_view name, const NameScope& scope) const;

  ScopedValue TypeOf(const DataType& type, const NameScope& scope) const;

  ScopedValue TypeReferredTo(const Expr& reference,
                             const NameScope& where) const;

  ScopedValue TypeStandingIn(const DataType& type, const NameScope& scope,
                             const GivenSpecialization* within) const;

  const GivenSpecialization& Keep(const GivenSpecialization& written) const;

  const PackedOver* AddPackedOver(const DataType& type, const NameScope& where,
                                  const PackedOver* inner) const;

  void AddPackedDimensions(const DataType& type, const NameScope& where,
                           ScopedValue& value) const;

  std::optional<ScopedValue> IndexTypeOf(const Expr& dim,
                                         const NameScope& where) const;

  ScopedValue TypeNamedBy(const Expr& prefix, const NameScope& scope) const;

  const NameScope& MembersOf(const ScopedValue& object) const;

  ScopedValue BaseValueOf(const NameScope& members) const;

  ScopedValue BaseAbove(const NameScope& members, BaseClassClimb& climb) const;

  ScopedValue StdBaseOf(const ScopedValue& object,
                        std::string_view method) const;

  ScopedValue ObjectReachedBy(std::string_view name,
                              const NameScope& scope) const;

  ValueSymbol SymbolNamedBy(const Expr& e, const NameScope& scope) const;

  ConstantKind ConstantNamedBy(const Expr& name, const NameScope& scope) const;

  ConstantKind ConstantNamed(std::string_view name,
                             const NameScope& scope) const;

  const Expr* ModuleSpecparamValue(std::string_view name,
                                   const NameScope& scope) const;

  bool Declares(std::string_view name, const NameScope& scope) const;

  ValueSymbol SymbolNamed(std::string_view name, const NameScope& scope) const;

  const ValueSymbol* FindHere(std::string_view name,
                              const NameScope& scope) const;

  static const ValueSymbol& UnknownMember();

  std::optional<ScopedValue> StructMemberOf(const ScopedValue& holder,
                                            std::string_view name) const;

  bool DeclaresPackage(std::string_view name) const;

  bool PackageLacks(std::string_view package, std::string_view name) const;

  const ModuleItem* FunctionNamedBy(const Expr& e,
                                    const NameScope& scope) const;

  MethodResult MethodOn(const ScopedValue& receiver, std::string_view name,
                        bool has_with) const;

  void DeclareIterator(const Expr& call, const NameScope& scope,
                       NameScope& with) const;

 private:
  void DeclareModule(const ModuleDecl& decl, const NameScope& outer) const;

  void DeclareClass(const ClassDecl& cls, NameScope& scope) const;

  void DeclareClassMember(const ClassMember& member, NameScope& scope) const;

  void DeclareImplicitNets(const ModuleItem& item, NameScope& scope) const;

  void DeclareImplicitNet(const Expr* net, NameScope& scope) const;

  void DeclareImport(const ImportItem& import, NameScope& scope) const;

  ValueSymbol Find(std::string_view name, const NameScope& scope) const;

  ValueSymbol FindType(std::string_view name, SourceLoc used_at,
                       const NameScope& scope) const;

  const ValueSymbol* FindInClass(std::string_view name,
                                 const NameScope& members) const;

  const DataType& TypeWrittenFor(const StructMember& member) const;

  const GivenSpecialization& KeepInside(
      const GivenSpecialization* inner,
      const GivenSpecialization& holder) const;

  void HandOnGiven(const GivenSpecialization& holder,
                   const RtlirModule* instance, ScopedValue& value) const;

  ScopedValue IndexQueueOf(const ScopedValue& array) const;

  ScopedValue ObjectDeclaring(const ScopedValue& object,
                              std::string_view name) const;

  void HandOnGivenOfObject(const ScopedValue& object, std::string_view name,
                           ScopedValue& value) const;

  const ValueSymbol* FindInPackage(std::string_view name,
                                   const NameScope& package) const;

  ScopedValue ClassOfSymbol(const ValueSymbol& symbol,
                            const AppliedArguments& arguments) const;

  ValueSymbol FindScoped(std::string_view prefix, std::string_view name,
                         const AppliedArguments& arguments) const;

  ValueSymbol MemberOfClass(const ScopedValue& object,
                            std::string_view name) const;

  ValueSymbol FindQualified(const DataType& type, const NameScope& where) const;

  ScopedValue Resolve(const DataType& type, const std::vector<Expr*>& dims,
                      const NameScope& where) const;

  const Expr* OperatorOperandOf(const DataType& type,
                                const NameScope& where) const;

  ScopedValue TypeNamedIn(const Expr& operand, const NameScope& where) const;

  ScopedValue ResolveNames(const DataType& type, const NameScope& where) const;

  ScopedValue ResolveName(const DataType& type, const NameScope& where) const;

  ScopedValue TypeOfSymbol(const ValueSymbol& named,
                           std::string_view written) const;

  void TakeGiven(const ValueSymbol& named, const DataType& type,
                 const NameScope& where, ScopedValue& value) const;

  void TakeReferent(const std::vector<DataType>& given, const NameScope& where,
                    ScopedValue& reference) const;

  void TakeArguments(const ValueSymbol& named,
                     const AppliedArguments& arguments,
                     ScopedValue& value) const;

  const NameScope* SpecializationOf(const ValueSymbol& named,
                                    const AppliedArguments& arguments) const;

  std::unique_ptr<BoundScope> StartBinding(const NameScope& generic,
                                           const NameScope& outer) const;

  std::unique_ptr<BoundScope> StartSpecialization(const ValueSymbol& named,
                                                  const NameScope& from) const;

  const NameScope& FinishSpecialization(
      std::unique_ptr<BoundScope> fresh) const;

  bool HaveOneMeaning(const GivenSpecialization& a,
                      const GivenSpecialization& b) const;

  bool AreSameArguments(const std::vector<BoundValue>& a,
                        const std::vector<BoundValue>& b) const;

  const NameScope& Intern(std::unique_ptr<BoundScope> fresh) const;

  void Discard(std::unique_ptr<BoundScope> fresh) const;

  ScopedValue TypeHeldBy(const ValueSymbol& symbol) const;

  ScopedValue DefaultOf(const DataType& type, const NameScope& into,
                        const BoundScope& bound) const;

  void BindTypes(const std::vector<TypeParameter>& parameters,
                 const std::unordered_map<std::string_view, DataType>& given,
                 const NameScope& from, NameScope& into,
                 BoundScope& bound) const;

  const NameScope& BindInstance(
      const ModuleDecl& decl,
      const std::unordered_map<std::string_view, DataType>& given,
      const ModuleItem* instance, const NameScope& from) const;

  void BindInterfacePorts(const ModuleDecl& decl, const ModuleItem& instance,
                          const NameScope& from, BoundScope& bound) const;

  ScopedValue ConnectionOf(const ModuleItem& instance, std::size_t index,
                           std::string_view port, const NameScope& from) const;

  const NameScope* InstanceNamed(const ValueSymbol& symbol) const;

  struct ScopeAt;

  struct NamedScopes;

  struct PathStep;

  struct PathEnd;

  const NameScope& ScopeOfStatement(const Stmt& stmt,
                                    const NameScope& outer) const;

  const NameScope& ScopeOfItem(const ModuleItem& item,
                               const NameScope& outer) const;

  const InstancePoint* PointAround(const NameScope& scope) const;

  const std::vector<InstancePoint>& PointsBelow(const ValueSymbol& instance,
                                                const InstancePoint& at) const;

  const std::vector<InstancePoint>& InterfaceBuilds(
      const NameScope& members) const;

  void AddBlocksOf(const ModuleItem& item, std::string_view name,
                   const ScopeAt& in, std::vector<ScopeAt>& found) const;

  void AddBlocks(std::string_view name, const ScopeAt& in,
                 std::vector<ScopeAt>& found) const;

  NamedScopes ScopesNamed(std::string_view name, const ScopeAt& in) const;

  bool ReturnsAStructure(const NameScope& subroutine) const;

  bool NamesFunctionAround(const Expr& name, const NameScope& scope) const;

  NamedScopes ScopesSeen(std::string_view name, const ScopeAt& in) const;

  PathEnd Follow(const NamedScopes& named, std::span<const PathStep> steps,
                 std::string_view item) const;

  std::optional<ScopedValue> FollowFromTop(std::span<const PathStep> steps,
                                           std::string_view item) const;

  std::optional<ScopedValue> FollowAbove(const InstancePoint& point,
                                         std::span<const PathStep> steps,
                                         std::string_view item) const;

  std::optional<ScopedValue> FollowFrom(const NameScope& scope,
                                        std::span<const PathStep> steps,
                                        std::string_view item) const;

  static const Expr* StartOf(const Expr* path, std::vector<PathStep>& steps);

  std::optional<ScopedValue> MemberThroughPath(const Expr& access,
                                               const NameScope& scope) const;

  std::optional<ScopedValue> ScopeBelow(const ScopedValue& holder,
                                        std::string_view name) const;

  const NameScope* InterfaceNamed(const DataType& type,
                                  const NameScope& where) const;

  ScopedValue ValueOfSymbol(const ValueSymbol& symbol) const;

  ScopedValue ValueOfIdentifier(const Expr& e, const NameScope& scope) const;

  ScopedValue ValueOfSelect(const Expr& e, const NameScope& scope) const;

  ScopedValue ValueOfAccess(const Expr& access, const Expr& written,
                            const NameScope& scope) const;

  ScopedValue ValueOfCast(const Expr& cast, const NameScope& scope) const;

  ScopedValue ValueOfConcatenation(const Expr& e, const NameScope& scope) const;

  ScopedValue ValueBehindScope(const Expr& name, const NameScope& scope) const;

  ScopedValue ValueOfName(const Expr& name, const Expr& written,
                          const NameScope& scope) const;

  std::optional<ScopedValue> MemberOf(const ScopedValue& holder,
                                      std::string_view name) const;

  NameScope unit_scope_;
  std::deque<NameScope> package_scopes_;
  std::unordered_map<std::string_view, const NameScope*> packages_;
  std::unordered_map<std::string_view, const ModuleDecl*> module_names_;
  mutable std::unordered_map<const ModuleDecl*, NameScope> modules_;
  mutable std::unordered_map<const ClassDecl*, NameScope> classes_;
  mutable std::set<std::pair<const DataType*, const NameScope*>> resolving_;
  mutable std::vector<OpenDefault> open_defaults_;
  mutable std::map<std::pair<const DataType*, const NameScope*>, PackedOver>
      packed_over_;
  mutable std::unordered_map<const StructMember*, DataType> member_types_;
  mutable std::set<GivenSpecialization> written_specializations_;
  mutable std::unordered_map<const Expr*, std::optional<DataType>> index_types_;
  bool binds_ = false;
  mutable std::unordered_map<const NameScope*,
                             std::vector<std::unique_ptr<BoundScope>>>
      bound_;
  mutable std::size_t bound_count_ = 0;
  mutable std::vector<std::unique_ptr<BoundScope>> discarded_;
  std::deque<NameScope> locals_;
  mutable std::vector<const NameScope*> specializations_;
  mutable std::unordered_set<const NameScope*> listed_specializations_;
  mutable const InstancePoint* here_ = nullptr;
  std::vector<const InstancePoint*> tops_;
  std::unordered_map<const ModuleDecl*, std::vector<const RtlirModule*>>
      interfaces_;
  mutable std::unordered_map<const NameScope*, std::vector<InstancePoint>>
      interface_builds_;
  mutable std::map<std::pair<const ModuleItem*, const InstancePoint*>,
                   std::vector<InstancePoint>>
      points_below_;
  mutable std::unordered_map<const Expr*, std::vector<DataType>>
      written_arguments_;
  mutable bool left_instance_ = false;
  mutable bool saw_blocks_ = false;
  mutable std::map<std::pair<const void*, const NameScope*>, NameScope>
      named_scopes_;
  mutable std::map<
      std::tuple<const ModuleItem*, const NameScope*, const ModuleDecl*>,
      const NameScope*>
      instances_;
  mutable std::map<std::pair<const std::vector<ModuleItem*>*, const NameScope*>,
                   GenerateBlockScope>
      generate_blocks_;
};

const NameScope& BodyAround(const NameScope& scope);

const NameScope* CallerOf(const NameScope* scope);

bool IsAutomaticBody(const NameScope& body);

void DeclareFormals(const std::vector<FunctionArg>& formals, NameScope& scope);

void DeclareResult(const ModuleItem& function, NameScope& scope);

void DeclareOther(std::string_view name, NameScope& scope);

void DeclareData(std::string_view name, const DataType& type,
                 const std::vector<Expr*>& dims, NameScope& scope);

bool IsBuiltinMethodNameWithoutArguments(std::string_view name);

bool SameType(const ScopedValue& a, const ScopedValue& b);

ScopedValue EnclosingObject(const NameScope& scope);

ScopedValue ObjectOfClass(const NameScope* members);

}  // namespace delta
