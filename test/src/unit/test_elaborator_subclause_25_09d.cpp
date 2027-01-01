#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>
#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "fixture_elaborator.h"
#include "helpers_diagnostic_view.h"
#include "helpers_reported_error.h"
#include "helpers_std_object_paths.h"

using namespace delta;

namespace {

constexpr const char* kDefparamMsg =
    "interface instance targeted by a defparam declared outside the interface "
    "cannot be assigned to a virtual interface";

DiagnosticView Elab(ElabFixture& f, const std::string& src) {
  ElaborateSrc(src, f);
  return f.diag.Diagnostics();
}

TEST(VirtualInterfaceDefparam, ADefparamOnANestedInstanceRefusesTheOuter) {
  ElabFixture f;
  const auto& d = Elab(f,
                       "interface ibus #(parameter W = 8); endinterface\n"
                       "interface obus; ibus i(); endinterface\n"
                       "module top;\n"
                       "  obus o();\n"
                       "  obus p();\n"
                       "  defparam o.i.W = 16;\n"
                       "  virtual obus v;\n"
                       "  initial v = o;\n"
                       "  initial v = p;\n"
                       "endmodule\n");
  EXPECT_TRUE(ReportedError(d, kDefparamMsg, 8, "25.9"));
  EXPECT_FALSE(ReportedError(d, kDefparamMsg, 9, "25.9"));
}

TEST(VirtualInterfaceDefparam,
     DISABLED_ADefparamInAnotherModuleRefusesTheInstance) {
  ElabFixture f;
  const auto& d = Elab(f,
                       "interface pbus #(parameter W = 8); endinterface\n"
                       "module other; defparam top.u.W = 16; endmodule\n"
                       "module top;\n"
                       "  pbus u();\n"
                       "  pbus w();\n"
                       "  other o();\n"
                       "  virtual pbus vif;\n"
                       "  initial vif = u;\n"
                       "  initial vif = w;\n"
                       "endmodule\n");
  EXPECT_TRUE(ReportedError(d, kDefparamMsg, 8, "25.9"));
  EXPECT_FALSE(ReportedError(d, kDefparamMsg, 9, "25.9"));
}

TEST(VirtualInterfaceDefparam,
     DISABLED_ATargetedInstancePassedToAVirtualInterfaceFormalIsRefused) {
  ElabFixture f;
  const auto& d = Elab(f,
                       "interface pbus #(parameter W = 8); endinterface\n"
                       "class C;\n"
                       "  function new(virtual pbus v); endfunction\n"
                       "  task m(virtual pbus v); endtask\n"
                       "endclass\n"
                       "module top;\n"
                       "  pbus u();\n"
                       "  pbus w();\n"
                       "  defparam u.W = 16;\n"
                       "  task t(virtual pbus v); endtask\n"
                       "  function void g(virtual pbus v); endfunction\n"
                       "  C c;\n"
                       "  initial begin\n"
                       "    t(u);\n"
                       "    g(u);\n"
                       "    c = new(u);\n"
                       "    c.m(u);\n"
                       "    t(w);\n"
                       "  end\n"
                       "endmodule\n");
  for (uint32_t line : {14U, 15U, 16U, 17U}) {
    EXPECT_TRUE(ReportedError(d, kDefparamMsg, line, "25.9")) << line;
  }
  EXPECT_FALSE(ReportedError(d, kDefparamMsg, 18, "25.9"));
}

TEST(VirtualInterfaceDefparam,
     DISABLED_ATargetedInstanceAsADeclarationsInitializerIsRefused) {
  ElabFixture f;
  const auto& d = Elab(f,
                       "interface pbus #(parameter W = 8); endinterface\n"
                       "module top;\n"
                       "  pbus u();\n"
                       "  pbus w();\n"
                       "  defparam u.W = 16;\n"
                       "  virtual pbus vif = u;\n"
                       "  virtual pbus vok = w;\n"
                       "endmodule\n");
  EXPECT_TRUE(ReportedError(d, kDefparamMsg, 6, "25.9"));
  EXPECT_FALSE(ReportedError(d, kDefparamMsg, 7, "25.9"));
}

constexpr const char* kPortMsg =
    "virtual interface cannot be used as a port type";

void ExpectPortRefused(const std::string& src, const char* refused,
                       const char* accepted) {
  ElabFixture f;
  ElaborateSrc(src, f, refused);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kPortMsg, 2, "25.9"));
  ElabFixture g;
  ElaborateSrc(src, g, accepted);
  EXPECT_FALSE(ReportedError(g.diag.Diagnostics(), kPortMsg, 4, "25.9"));
}

TEST(VirtualInterfacePort, AnInterfacesPortIsRefused) {
  ExpectPortRefused(
      "interface sb; endinterface\n"
      "interface I2(input virtual sb v);\n"
      "endinterface\n"
      "interface I3(input logic a);\n"
      "endinterface\n",
      "I2", "I3");
}

TEST(VirtualInterfacePort, AProgramsPortIsRefused) {
  ExpectPortRefused(
      "interface sb; endinterface\n"
      "program p(input virtual sb v);\n"
      "endprogram\n"
      "program q(input logic a);\n"
      "endprogram\n",
      "p", "q");
}

TEST(VirtualInterfacePort, AModulesRefPortIsRefused) {
  ExpectPortRefused(
      "interface sb; endinterface\n"
      "module m(ref virtual sb v);\n"
      "endmodule\n"
      "module n(ref logic a);\n"
      "endmodule\n",
      "m", "n");
}

constexpr const char* kUnionMsg =
    "virtual interface cannot be used as a member of a union";

TEST(VirtualInterfaceUnionMember, AUnionTypedefInAPackageIsRefused) {
  ElabFixture f;
  const auto& d = Elab(f,
                       "interface sb; endinterface\n"
                       "package pk;\n"
                       "  typedef union { virtual sb v; int i; } u_t;\n"
                       "  typedef struct { virtual sb v; int i; } s_t;\n"
                       "endpackage\n");
  EXPECT_TRUE(ReportedError(d, kUnionMsg, 3, "25.9"));
  EXPECT_FALSE(ReportedError(d, kUnionMsg, 4, "25.9"));
}

TEST(VirtualInterfaceUnionMember, AUnionTypedefInAClassIsRefused) {
  ElabFixture f;
  const auto& d = Elab(f,
                       "interface sb; endinterface\n"
                       "class C;\n"
                       "  typedef union { virtual sb v; int i; } u_t;\n"
                       "  typedef struct { virtual sb v; int i; } s_t;\n"
                       "endclass\n");
  EXPECT_TRUE(ReportedError(d, kUnionMsg, 3, "25.9"));
  EXPECT_FALSE(ReportedError(d, kUnionMsg, 4, "25.9"));
}

constexpr const char* kParamMsg =
    "virtual interface parameter values do not match the interface instance";

TEST(VirtualInterfaceParameters,
     DISABLED_AVirtualInterfaceKeepingDefaultsRefusesAnOverriddenInstance) {
  ElabFixture f;
  const auto& d = Elab(f,
                       "interface PBus #(parameter WIDTH = 8); endinterface\n"
                       "module top;\n"
                       "  PBus #(16) p16();\n"
                       "  PBus p8();\n"
                       "  virtual PBus v8;\n"
                       "  initial begin\n"
                       "    v8 = p16;\n"
                       "    v8 = p8;\n"
                       "  end\n"
                       "endmodule\n");
  EXPECT_TRUE(ReportedError(d, kParamMsg, 7, "25.9"));
  EXPECT_FALSE(ReportedError(d, kParamMsg, 8, "25.9"));
}

TEST(VirtualInterfaceParameters,
     DISABLED_ATypeParameterIsPartOfTheVirtualInterfaceType) {
  ElabFixture f;
  const auto& d = Elab(f,
                       "interface TBus #(parameter type T = int); "
                       "endinterface\n"
                       "module top;\n"
                       "  TBus #(logic) tl();\n"
                       "  TBus ti();\n"
                       "  TBus #(int) tj();\n"
                       "  virtual TBus v;\n"
                       "  initial begin\n"
                       "    v = tl;\n"
                       "    v = ti;\n"
                       "    v = tj;\n"
                       "  end\n"
                       "endmodule\n");
  EXPECT_TRUE(ReportedError(d, kParamMsg, 8, "25.9"));
  EXPECT_FALSE(ReportedError(d, kParamMsg, 9, "25.9"));
  EXPECT_FALSE(ReportedError(d, kParamMsg, 10, "25.9"));
}

TEST(VirtualInterfaceParameters, DeclarationsMatchingNoInstanceAreLegal) {
  ElabFixture f;
  ElaborateSrc(
      "interface PBus #(parameter WIDTH = 8); endinterface\n"
      "module top;\n"
      "  PBus #(16) p16();\n"
      "  virtual PBus #(35) v35;\n"
      "  virtual PBus v8;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

TEST(VirtualInterfaceParameters, AParameterNamedWithNoValueKeepsItsDefault) {
  ElabFixture f;
  ElaborateSrc(
      "interface PBus #(parameter WIDTH = 8); endinterface\n"
      "module top;\n"
      "  PBus #(.WIDTH()) p8();\n"
      "  virtual PBus v;\n"
      "  virtual PBus #(8) v8;\n"
      "  initial begin\n"
      "    v = p8;\n"
      "    v8 = p8;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

TEST(VirtualInterfaceModportAssignment, AVirtualInterfaceOfAnotherModport) {
  ElabFixture f;
  const auto& d = Elab(f,
                       "interface PBus;\n"
                       "  logic a;\n"
                       "  modport phy(input a);\n"
                       "  modport mon(input a);\n"
                       "endinterface\n"
                       "module top;\n"
                       "  virtual PBus.phy a, c;\n"
                       "  virtual PBus.mon b;\n"
                       "  initial a = b;\n"
                       "  initial a = c;\n"
                       "endmodule\n");
  EXPECT_TRUE(
      ReportedError(d, "virtual interface modports do not match", 9, "25.9"));
  EXPECT_FALSE(
      ReportedError(d, "virtual interface modports do not match", 10, "25.9"));
}

constexpr const char* kPatternSource =
    "interface vbus; logic a; endinterface\n"
    "interface other; logic a; endinterface\n"
    "module top;\n"
    "  vbus w(), x();\n"
    "  other u();\n";

constexpr const char* kPatternMsg =
    "interface instance 'u' of type 'other' is not compatible with virtual "
    "interface element type 'vbus'";

TEST(VirtualInterfaceArrayPattern,
     DISABLED_AModuleItemPatternOfAnotherInterfaceIsRefused) {
  ElabFixture f;
  const auto& d = Elab(f, std::string(kPatternSource) +
                              "  virtual vbus m[2] = '{w, u};\n"
                              "  virtual vbus k[2] = '{w, x};\n"
                              "endmodule\n");
  EXPECT_TRUE(ReportedError(d, kPatternMsg, 6, "25.9"));
  EXPECT_FALSE(ReportedError(d, "is not compatible", 7, "25.9"));
}

TEST(VirtualInterfaceArrayPattern,
     ABlockItemPatternOfAnotherInterfaceIsRefused) {
  ElabFixture f;
  const auto& d = Elab(f, std::string(kPatternSource) +
                              "  initial begin\n"
                              "    automatic virtual vbus m[2] = '{w, u};\n"
                              "    automatic virtual vbus k[2] = '{w, x};\n"
                              "  end\n"
                              "endmodule\n");
  EXPECT_TRUE(ReportedError(d, kPatternMsg, 7, "25.9"));
  EXPECT_FALSE(ReportedError(d, "is not compatible", 8, "25.9"));
}

TEST(VirtualInterfaceArrayPattern, AVirtualInterfaceElementKeepsItsType) {
  ElabFixture f;
  const auto& d = Elab(f,
                       "interface vbus; endinterface\n"
                       "interface other; endinterface\n"
                       "module top;\n"
                       "  vbus w(); vbus s[2]();\n"
                       "  virtual vbus v; virtual other o;\n"
                       "  initial begin\n"
                       "    automatic virtual vbus k[3] = '{v, null, s[1]};\n"
                       "    automatic virtual vbus m[2] = '{w, o};\n"
                       "  end\n"
                       "endmodule\n");
  EXPECT_FALSE(ErrorOnLine(d, 7));
  EXPECT_TRUE(ReportedError(d,
                            "virtual interface 'o' of type 'other' is not "
                            "compatible with element type 'vbus'",
                            8, "25.9"));
}

TEST(VirtualInterfaceElaboration, ATimeOrUnsizedLiteralIsNoVirtualInterface) {
  ElabFixture f;
  const auto& d = Elab(f,
                       "interface bus; endinterface\n"
                       "module t;\n"
                       "  virtual bus v;\n"
                       "  bit eq;\n"
                       "  initial eq = (v == 1ns);\n"
                       "  initial v = '1;\n"
                       "endmodule\n");
  EXPECT_TRUE(ReportedError(d,
                            "virtual interface can only be compared with "
                            "another virtual interface, an interface "
                            "instance, or null",
                            5, "25.9"));
  EXPECT_TRUE(ReportedError(d,
                            "virtual interface can only be assigned from "
                            "another virtual interface, an interface "
                            "instance, or null",
                            6, "25.9"));
}

TEST(VirtualInterfaceArrayPattern, ASubroutinesPatternIsChecked) {
  ElabFixture f;
  const auto& d =
      Elab(f, std::string(kPatternSource) +
                  "  virtual vbus v;\n"
                  "  task automatic t(virtual other v, virtual vbus u);\n"
                  "    virtual vbus a[2] = '{w, v};\n"
                  "    virtual vbus b[2] = '{w, u};\n"
                  "    virtual other c[1] = '{v};\n"
                  "  endtask\n"
                  "  function automatic void g();\n"
                  "    virtual vbus a[2] = '{w, u};\n"
                  "  endfunction\n"
                  "endmodule\n");
  EXPECT_TRUE(ReportedError(d,
                            "virtual interface 'v' of type 'other' is not "
                            "compatible with element type 'vbus'",
                            8, "25.9"));
  EXPECT_FALSE(ErrorOnLine(d, 9));
  EXPECT_FALSE(ErrorOnLine(d, 10));
  EXPECT_TRUE(ReportedError(d, kPatternMsg, 13, "25.9"));
}

TEST(VirtualInterfaceArrayPattern, ADefaultOrAReplicationFillsTheArray) {
  ElabFixture f;
  const auto& d =
      Elab(f, std::string(kPatternSource) +
                  "  initial begin\n"
                  "    automatic virtual vbus a[2] = '{default: w};\n"
                  "    automatic virtual vbus b[2] = '{2{w}};\n"
                  "    automatic virtual vbus c[3] = '{w, x};\n"
                  "    automatic virtual vbus e[2] = '{default: u};\n"
                  "  end\n"
                  "endmodule\n");
  EXPECT_FALSE(ErrorOnLine(d, 7));
  EXPECT_FALSE(ErrorOnLine(d, 8));
  EXPECT_TRUE(ReportedError(d,
                            "assignment pattern has 2 elements, but array "
                            "dimension requires 3",
                            9, "10.9.1"));
  EXPECT_EQ(d.Count([](const Diagnostic& each) { return each.loc.line == 9; }),
            1u);
  EXPECT_TRUE(ReportedError(d, kPatternMsg, 10, "25.9"));
}

TEST(StdObjectsOfInterfaces, ABlockIsNamedThroughAPortOrAVirtualInterface) {
  const std::string kInterface =
      "interface ifc;\n  if (1) begin : g\n    {objects}\n"
      "    if (1) begin : h\n      semaphore s;\n    end\n  end\n"
      "endinterface\n";
  ExpectStdObjectsJudged(kInterface +
                             "module leaf (ifc p);\n"
                             "  initial begin {use} end\nendmodule\n"
                             "module top;\n  ifc i ();\n  leaf u (i);\n"
                             "endmodule\n",
                         "p.g.");
  const std::string kVirtual =
      kInterface +
      "class K;\n  virtual ifc v;\nendclass\nmodule top;\n  ifc i ();\n"
      "  ifc j ();\n  virtual ifc v = i;\n  K k = new;\n"
      "  initial begin {use} end\nendmodule\n";
  ExpectStdObjectsJudged(kVirtual, "v.g.");
  ExpectStdObjectsJudged(kVirtual, "k.v.g.");
  ExpectStdReport(kVirtual, "v.g.h.s.put(1, 2);", kSemaphorePutGivenTwo, "G.3");
}

TEST(StdObjectsOfInterfaces, BuildsThatDifferAreNotJudgedAsOne) {
  const std::string kInterface =
      "interface ifc #(bit P = 0);\n  if (P) begin : g\n    {objects}\n"
      "  end\n  else begin : g\n    mailbox #(int) w;\n  end\n"
      "endinterface\n";
  EXPECT_TRUE(ElabOk(StdObjectsHeldBy(
      kInterface + "module top;\n  ifc #(0) i ();\n  ifc #(1) j ();\n"
                   "  virtual ifc #(0) v = i;\n  initial begin {use} end\n"
                   "endmodule\n",
      "v.g.w = new;")));
}

TEST(StdObjectsOfInterfaces, AFunctionCalledIsItsResultAndNotItsScope) {
  ExpectStdReport(
      "interface ifc;\n  semaphore held = new;\n"
      "  function automatic semaphore f();\n    return held;\n"
      "  endfunction\nendinterface\nmodule top;\n  ifc i ();\n"
      "  virtual ifc v = i;\n  initial begin {use} end\nendmodule\n",
      "v.f().put(1, 2);", kSemaphorePutGivenTwo, "G.3");
}

TEST(StdObjectsOfInterfaces, AnInterfaceWithoutAnInstanceIsStillRead) {
  ExpectStdObjectsJudged(
      "interface ifc;\n  {objects}\nendinterface\nmodule top;\n"
      "  virtual ifc v;\n  initial begin {use} end\nendmodule\n",
      "v.");
}

constexpr const char* kNotFromOther =
    "virtual interface can only be assigned from another virtual interface, "
    "an interface instance, or null";

TEST(VirtualInterfaceComponentUse,
     NoExpressionOfAContinuousAssignmentHoldsOne) {
  ElabFixture f;
  const auto& d = Elab(f,
                       "interface ifc; logic d; endinterface\n"
                       "module m;\n"
                       "  virtual ifc v;\n"
                       "  logic a, x, z;\n"
                       "  logic [1:0] y;\n"
                       "  assign x = a & v.d;\n"
                       "  assign y = {a, v.d};\n"
                       "  initial z = a & v.d;\n"
                       "endmodule\n");
  ExpectErrorsOn(d, "virtual interface cannot be used in continuous assignment",
                 {6, 7}, "25.9");
  ExpectNoErrorOn(d, {8});
}

TEST(VirtualInterfaceOperators, CaseEqualityIsNoneOfThem) {
  ElabFixture f;
  const auto& d = Elab(f,
                       "interface ifc; endinterface\n"
                       "module m;\n"
                       "  ifc u();\n"
                       "  virtual ifc v;\n"
                       "  bit r;\n"
                       "  initial begin\n"
                       "    r = v === u;\n"
                       "    r = v !== null;\n"
                       "    r = v == null;\n"
                       "    r = v != u;\n"
                       "  end\n"
                       "endmodule\n");
  ExpectErrorsOn(d, "operator is not allowed on virtual interface", {7, 8},
                 "25.9");
  ExpectNoErrorOn(d, {9, 10});
}

std::string WithTwoInterfaces(std::string_view items) {
  return std::string(
             "interface ifc #(parameter W = 8); endinterface\n"
             "interface jfc; endinterface\n"
             "module m; bit r;\n  ")
      .append(items)
      .append("\nendmodule\n");
}

TEST(VirtualInterfaceNames, TheEmptyEscapedNameIsCheckedAsAnyOther) {
  const struct {
    const char* items;
    const char* message;
  } kRefused[] = {
      {"int \\ ; virtual ifc v; initial v = \\ ;", kNotFromOther},
      {"virtual ifc \\ ; initial \\ = 5;", kNotFromOther},
      {"int \\ ; virtual ifc v; initial r = v == \\ ;",
       "virtual interface can only be compared with another virtual interface, "
       "an interface instance, or null"},
      {"jfc \\ (); virtual ifc v; initial v = \\ ;",
       "virtual interface assignment from interface instance of incompatible "
       "type"},
      {"ifc \\ (); virtual ifc v; defparam \\ .W = 16; initial v = \\ ;",
       kDefparamMsg}};
  for (const auto& refused : kRefused) {
    SCOPED_TRACE(refused.items);
    ElabFixture f;
    EXPECT_TRUE(ReportedError(Elab(f, WithTwoInterfaces(refused.items)),
                              refused.message, 4, "25.9"));
  }
  for (const char* items : {"ifc \\ (); virtual ifc v; initial v = \\ ;",
                            "virtual ifc \\ , v; initial v = \\ ;"}) {
    SCOPED_TRACE(items);
    EXPECT_TRUE(ElabOk(WithTwoInterfaces(items)));
  }
}

TEST(VirtualInterfaceNet, ItsTypeIsRefusedAndItsUsesAreNotJudgedAgain) {
  ElabFixture f;
  const auto& d = Elab(f,
                       "interface ifc; endinterface\n"
                       "module m;\n"
                       "  ifc u();\n"
                       "  virtual ifc a;\n"
                       "  wire virtual ifc w;\n"
                       "  bit r;\n"
                       "  initial begin\n"
                       "    r = a == w;\n"
                       "    r = w == a;\n"
                       "    r = w == u;\n"
                       "    a = w;\n"
                       "    w = a;\n"
                       "    w = u;\n"
                       "  end\n"
                       "endmodule\n");
  EXPECT_TRUE(ReportedError(d, "net data type must be 4-state", 5, "6.7.1"));
  ExpectErrorsOn(d, "net 'w' cannot be the target of a procedural assignment",
                 {12}, "10.4");
  ExpectNoErrorOn(d, {8, 9, 10, 11});
}

TEST(VirtualInterfaceParameters, AValueWrittenOnOneSideMayBeTheOthersDefault) {
  EXPECT_TRUE(
      ElabOk("interface pbus #(parameter W = 8); endinterface\n"
             "module top;\n"
             "  virtual pbus #(8) a;\n"
             "  virtual pbus b;\n"
             "  initial a = b;\n"
             "endmodule\n"));
}

TEST(VirtualInterfaceElaboration, AnIntTakesNoVirtualInterface) {
  ElabFixture f;
  EXPECT_TRUE(ReportedError(Elab(f,
                                 "interface ifc; endinterface\n"
                                 "module m;\n"
                                 "  virtual ifc v;\n"
                                 "  int x;\n"
                                 "  initial x = v;\n"
                                 "endmodule\n"),
                            "virtual interface cannot be assigned to a "
                            "non-virtual-interface variable",
                            5, "25.9"));
}

TEST(VirtualInterfaceDefparam, ADefparamOnAModulesInstanceChangesNoInterface) {
  EXPECT_TRUE(
      ElabOk("interface ifc; endinterface\n"
             "module sub #(parameter int P = 1); endmodule\n"
             "module m;\n"
             "  ifc i();\n"
             "  sub u();\n"
             "  virtual ifc v;\n"
             "  defparam u.P = 3;\n"
             "  initial v = i;\n"
             "endmodule\n"));
}

TEST(VirtualInterfaceElaboration, AModuleIsNoTypeOfAVirtualInterface) {
  ElabFixture f;
  EXPECT_TRUE(ReportedError(Elab(f,
                                 "module m;\n"
                                 "endmodule\n"
                                 "module top;\n"
                                 "  virtual m v;\n"
                                 "endmodule\n"),
                            "unknown interface 'm' in virtual interface "
                            "declaration",
                            4, "25.9"));
}

TEST(VirtualInterfaceElaboration, AnInterfaceWithANamelessPortIsAType) {
  EXPECT_TRUE(
      ElabOk("interface ifc({a, b});\n"
             "  input a, b;\n"
             "endinterface\n"
             "module top;\n"
             "  virtual ifc v;\n"
             "endmodule\n"));
}

TEST(VirtualInterfaceElaboration,
     AnUnknownInterfaceIsReportedWhereverItStands) {
  ElabFixture f;
  ElaborateSrc(R"(interface a_if;
  logic v;
  modport mp(input v);
endinterface
class c_t #(type T = int);
endclass
class e_t #(type T = virtual a_if);
endclass
class f_t #(type T = virtual gone_if);
endclass
class g_t extends c_t #(virtual a_if.mp);
endclass
class h_t extends c_t #(virtual gone_if);
endclass
class p_t;
  c_t #(virtual a_if) x;
  c_t #(virtual gone_if) y;
endclass
module m #(type T = virtual a_if);
endmodule
module n #(type T = virtual gone_if);
endmodule
module t;
  interface b_if;
  endinterface
  typedef struct {
    virtual a_if.mp s;
    virtual b_if r;
    virtual gone_if q;
    virtual a_if.gone_mp o;
    virtual m n;
  } s_t;
  m #(virtual b_if) i ();
  m #(virtual gone_if) j ();
  m #(.T(virtual m)) k ();
  n #(int) l ();
  c_t #(virtual b_if) c;
  c_t #(.T(virtual gone_if)) d;
  c_t #(virtual a_if.gone_mp) e;
  typedef c_t #(virtual a_if) good_t;
  typedef c_t #(virtual gone_if) bad_t;
  parameter type P = virtual a_if;
  parameter type Q = virtual gone_if;
endmodule
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 13U);
  for (const uint32_t kLine : {9U, 13U, 17U, 21U, 29U, 34U, 38U, 41U, 43U}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "unknown interface 'gone_if' in virtual interface declaration", kLine,
        "25.9"))
        << kLine;
  }
  for (const uint32_t kLine : {31U, 35U}) {
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(),
                      "unknown interface 'm' in virtual interface declaration",
                      kLine, "25.9"))
        << kLine;
  }
  for (const uint32_t kLine : {30U, 39U}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "modport 'gone_mp' not found in interface 'a_if'",
                              kLine, "25.9"))
        << kLine;
  }
}

TEST(VirtualInterfaceElaboration, AStructuresMemberTakesNoBarredInterface) {
  ElabFixture f;
  ElaborateSrc(R"(interface in_if;
  logic v;
  initial v = 0;
endinterface
interface out_if;
  logic v;
  initial v = t.x;
endinterface
module t;
  logic x;
  typedef struct {
    virtual in_if a;
    virtual out_if b;
  } s_t;
  s_t s;
endmodule
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "interface 'out_if' contains references to objects outside "
                    "its body and cannot be used as a virtual interface",
                    13, "25.9"));
}

TEST(VirtualInterfaceElaboration, AnInterfaceAroundItsModuleIsNamed) {
  ElabFixture f;
  const auto& d = Elab(f, R"(class c_t #(type T = int);
endclass
module t;
  interface b_if;
    logic v;
    modport mp(input v);
  endinterface
  module n;
    typedef struct { virtual b_if s; } good_t;
    typedef struct { virtual gone_if s; } bad_t;
    c_t #(virtual b_if.mp) h;
    c_t #(virtual b_if.gone_mp) k;
  endmodule
  n i();
endmodule
)");
  EXPECT_EQ(f.diag.ErrorCount(), 2U);
  EXPECT_TRUE(ReportedError(
      d, "unknown interface 'gone_if' in virtual interface declaration", 10,
      "25.9"));
  EXPECT_TRUE(ReportedError(
      d, "modport 'gone_mp' not found in interface 'b_if'", 12, "25.9"));
}

TEST(VirtualInterfaceElaboration, AnArgumentInAProcedureIsReportedOnce) {
  ElabFixture f;
  const auto& d = Elab(f, R"(interface a_if;
  logic v;
endinterface
class c_t #(type T = int);
  static function void f();
  endfunction
endclass
module t;
  initial begin
    c_t #(virtual a_if) g;
    c_t #(virtual gone_if) h;
    g = null;
    h = null;
  end
  initial begin
    c_t #(virtual a_if)::f();
    c_t #(virtual gone_if)::f();
  end
endmodule
)");
  EXPECT_EQ(f.diag.ErrorCount(), 2U);
  EXPECT_TRUE(ReportedError(
      d, "unknown interface 'gone_if' in virtual interface declaration", 11,
      "25.9"));
  EXPECT_TRUE(ReportedError(
      d, "unknown interface 'gone_if' in virtual interface declaration", 17,
      "25.9"));
}

TEST(VirtualInterfaceElaboration, AnIndexTypesUnknownInterfaceIsReportedOnce) {
  ElabFixture f;
  ElaborateSrc(R"(class c_t #(type T = int);
  typedef struct { int a; } s_t;
  s_t s;
endclass
interface a_if;
endinterface
module t;
  int a [c_t #(virtual a_if)];
  int b [c_t #(virtual gone_if)];
endmodule
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unknown interface 'gone_if' in virtual interface declaration", 9,
      "25.9"));
}

}  // namespace
