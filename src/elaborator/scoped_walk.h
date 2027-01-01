#pragma once

#include <deque>
#include <initializer_list>
#include <memory>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/value_scopes.h"

namespace delta {

struct Attribute;
struct BinsOrOptions;
struct BindDirective;
struct ClassDecl;
struct ClassMember;
struct CompilationUnit;
struct ConstraintDistItem;
struct ConstraintItem;
struct CoverCrossDecl;
struct CovergroupDecl;
struct CovergroupValueRange;
struct DataType;
struct EventExpr;
struct Expr;
struct FunctionArg;
struct ModuleDecl;
struct ModuleItem;
struct PackageDecl;
struct PropertyExprNode;
struct RtlirModule;
struct SelectExpression;
struct SeqCycleDelay;
struct SeqLinearBody;
struct SeqLocalDecl;
struct SeqMatchAssign;
struct SpecifyItem;
struct SpecifyTerminal;
struct Stmt;

class ScopedWalk {
 public:
  explicit ScopedWalk(const CompilationUnit& unit)
      : own_scopes_(std::make_unique<ValueScopes>(unit)),
        scopes_(*own_scopes_) {}

  explicit ScopedWalk(ValueScopes& scopes) : scopes_(scopes) {}

  virtual ~ScopedWalk() = default;

  ScopedWalk(const ScopedWalk&) = delete;

  ScopedWalk& operator=(const ScopedWalk&) = delete;

  void WalkUnit(const CompilationUnit& unit);

  void WalkPackage(const PackageDecl& package);

  void WalkElaborated(const CompilationUnit& unit,
                      const std::vector<RtlirModule*>& tops);

 protected:
  virtual void VisitExpr(const Expr& e, const NameScope& scope) = 0;

  virtual void VisitType(const DataType& type, SourceLoc loc,
                         const NameScope& scope) = 0;

  virtual void VisitClass(const ClassDecl& cls, const NameScope& scope) = 0;

  virtual void VisitRange(const Expr&, const NameScope&) {}

  virtual void VisitUnpackedDim(const Expr&, const NameScope&) {}

  virtual void VisitStmt(const Stmt&, const NameScope&) {}

  virtual void VisitModule(const ModuleDecl&, const NameScope&) {}

  virtual void VisitItem(const ModuleItem&, const NameScope&) {}

  virtual void VisitMatchCall(const Expr&) {}

  virtual void VisitInstance(const ModuleItem&, const NameScope&) {}

  virtual void VisitCovergroup(const CovergroupDecl&, SourceLoc,
                               const NameScope&) {}

  void WalkExpr(const Expr* e, const NameScope& scope);

  virtual void VisitConstraints(const ClassMember&, const NameScope&) {}

  void WalkType(const DataType& type, SourceLoc loc, const NameScope& scope);

  void WalkTypes(const std::vector<DataType>& types, SourceLoc loc,
                 const NameScope& scope);

  SourceLoc UsedAt(const Expr& e) const;

  const ValueScopes& Scopes() const { return scopes_; }

  ValueScopes& ScopesForLocals() { return scopes_; }

  const RtlirModule* Elaborated() const { return elaborated_; }

 private:
  void WalkExprs(const std::vector<Expr*>& exprs, const NameScope& scope);

  void WalkEach(std::initializer_list<const Expr*> exprs,
                const NameScope& scope);

  void WalkAttributes(const std::vector<Attribute>& attrs,
                      const NameScope& scope);

  void WalkDims(const std::vector<Expr*>& dims, const NameScope& scope);

  void VisitRanges(const std::vector<Expr*>& bounds, const NameScope& scope);

  void VisitDims(const std::vector<Expr*>& dims, const NameScope& scope);

  void WalkParamPorts(
      const std::unordered_map<std::string_view, std::vector<Expr*>>& dims,
      const NameScope& scope);

  void WalkWith(const Expr& call, const NameScope& scope);

  void WalkInlineConstraint(const Expr& call, const NameScope& scope);

  const NameScope* OpenBindings(
      const std::unordered_set<std::string_view>& bound,
      const NameScope* outer);

  const NameScope* ScopeOfOperand(const Expr& whole, const Expr* operand,
                                  const NameScope* scope);

  void WalkDist(const std::vector<ConstraintDistItem>& items,
                const NameScope& scope);

  void WalkConstraints(const std::vector<ConstraintItem*>& items,
                       const NameScope& scope);

  void WalkEvents(const std::vector<EventExpr>& events, const NameScope& scope);

  void WalkDelay(const SeqCycleDelay& delay, const NameScope& scope);

  void WalkTargets(const std::vector<SeqMatchAssign>& items,
                   const NameScope& scope);

  void WalkLocals(const std::vector<SeqLocalDecl>& locals, SourceLoc loc,
                  NameScope& scope);

  void WalkSequence(const SeqLinearBody& body, const NameScope& scope);

  void WalkTree(const PropertyExprNode* tree, const NameScope& scope);

  void VisitTypeRanges(const DataType& type, const NameScope& scope);

  void WalkDeclaredType(const DataType& type, SourceLoc loc,
                        const NameScope& scope);

  void WalkDeclaredTypes(const std::vector<DataType>& types, SourceLoc loc,
                         const NameScope& scope);

  void WalkParamTypes(const std::vector<DataType>& types,
                      const std::vector<SourceLoc>& locs,
                      const NameScope& scope);

  void WalkHeader(const ClassDecl& cls, const NameScope& scope);

  void DeclareLoopNames(const Stmt& stmt, NameScope& scope);

  void WalkRandsequence(const Stmt& stmt, const NameScope& outer);

  void WalkCodeBlock(const std::vector<Stmt*>& stmts, const NameScope& outer);

  void WalkStmt(const Stmt* stmt, const NameScope& outer);

  void WalkFormals(const std::vector<FunctionArg>& formals, SourceLoc loc,
                   const NameScope& scope);

  void WalkBody(const ModuleItem& item, const NameScope& outer);

  void WalkSubroutine(const ModuleItem& item, const NameScope& scope);

  void WalkPropertyOrSequence(const ModuleItem& item, const NameScope& outer);

  void WalkValueRanges(const std::vector<CovergroupValueRange>& ranges,
                       const NameScope& scope);

  void WalkBins(const BinsOrOptions& bins, const NameScope& scope);

  void WalkBinsSelection(const SelectExpression* select,
                         const NameScope& scope);

  void WalkCross(const CoverCrossDecl& cross, const NameScope& scope);

  void WalkCovergroup(const CovergroupDecl& group, SourceLoc loc,
                      const NameScope& outer);

  void WalkDeclaredClass(const ClassDecl& cls, const NameScope& outer);

  void WalkClass(const ClassDecl& cls, const NameScope& scope);

  void WalkOutOfBlockBodies(const ClassDecl& cls, const NameScope& scope);

  bool IsBuilt(const std::vector<ModuleItem*>& block) const;

  void ReachSpecialization(const DataType& type, const NameScope& scope) const;

  void ReachSpecialization(const Expr& e, const NameScope& scope) const;

  void ReachBaseClass(const ClassDecl& cls, const NameScope& scope) const;

  void WalkGenerate(const ModuleItem& item, const NameScope& outer);

  void WalkGenerateBlock(const std::vector<ModuleItem*>& items,
                         std::string_view index, const NameScope& outer);

  void WalkInstance(const ModuleItem& item, const NameScope& scope);

  void WalkBind(const BindDirective& bind);

  void WalkClocking(const ModuleItem& item, const NameScope& scope);

  void WalkSpecify(const SpecifyItem& item, const NameScope& scope);

  void WalkTerminals(const std::vector<SpecifyTerminal>& terminals,
                     const NameScope& scope);

  void WalkItem(const ModuleItem& item, const NameScope& scope);

  void WalkItems(const std::vector<ModuleItem*>& items, const NameScope& scope);

  void WalkModule(const ModuleDecl& decl, const NameScope& scope);

  using InstanceSites = std::unordered_map<const ModuleItem*, const NameScope*>;

  struct WalkedModule {
    InstanceSites sites = {};
    bool depends_on_place = false;
  };

  std::vector<InstancePoint> InstancesBelow(const InstancePoint& at,
                                            const InstanceSites& sites) const;

  void WalkInstances(std::deque<InstancePoint>& reached);

  void WalkSpecialization(const NameScope& scope,
                          const std::deque<InstancePoint>& reached);

  std::unique_ptr<ValueScopes> own_scopes_;
  ValueScopes& scopes_;
  const RtlirModule* elaborated_ = nullptr;
  InstanceSites* instance_sites_ = nullptr;
  const SourceLoc* declared_at_ = nullptr;
};

}  // namespace delta
