#include <gtest/gtest.h>

#include <string>
#include <utility>
#include <vector>

#include "fixture_vpi_run.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_model_helpers3.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class NetDetailsOfARun : public VpiDesignRun {};

TEST_F(NetDetailsOfARun, ANetBitReachesItsIndicesWorkingOutward) {
  Run("module top; wire [1:0][2:0] w; endmodule\n");
  const std::vector<vpiHandle> kBits = ObjectsOf(vpiBit, By("top.w"));
  ASSERT_EQ(kBits.size(), 6U);
  EXPECT_EQ(IntegerOf(vpi_handle(vpiIndex, kBits[0])), 2);
  EXPECT_EQ(IntsOf(vpiIndex, kBits[0]), (std::vector<int>{2, 1}));
  EXPECT_EQ(IntsOf(vpiIndex, kBits[4]), (std::vector<int>{1, 0}));
}

TEST_F(NetDetailsOfARun, ANetInAnArrayNetReachesItsIndices) {
  Run("module top; wire [3:0] m [0:2]; wire n [0:2][4:5]; endmodule\n");
  vpiHandle m1 = vpi_handle_by_index(By("top.m"), 1);
  ASSERT_NE(m1, nullptr);
  EXPECT_EQ(IntegerOf(vpi_handle(vpiIndex, m1)), 1);
  EXPECT_EQ(IntsOf(vpiIndex, m1), (std::vector<int>{1}));
  vpiHandle n1 = vpi_handle_by_index(By("top.n"), 1);
  ASSERT_NE(n1, nullptr);
  EXPECT_EQ(IntsOf(vpiIndex, n1), (std::vector<int>{1}));
  vpiHandle n15 = vpi_handle_by_index(n1, 5);
  ASSERT_NE(n15, nullptr);
  EXPECT_EQ(vpi_get(vpiType, n15), vpiNet);
  EXPECT_EQ(IntegerOf(vpi_handle(vpiIndex, n15)), 5);
  EXPECT_EQ(IntsOf(vpiIndex, n15), (std::vector<int>{5, 1}));
}

TEST_F(NetDetailsOfARun, ANetReachesTheRangesItDeclares) {
  Run("module top; wire [3:0][1:2] p; wire [7:0] a [5:4][6:8]; wire s;\n"
      "  wire [2:1] b [0:1];\n"
      "endmodule\n");
  EXPECT_EQ(BoundsOf(By("top.p")), (std::vector<int>{3, 0, 1, 2}));
  EXPECT_EQ(IntegerOf(vpi_handle(vpiLeftRange, By("top.p"))), 3);
  EXPECT_EQ(IntegerOf(vpi_handle(vpiRightRange, By("top.p"))), 0);
  EXPECT_EQ(BoundsOf(By("top.a")), (std::vector<int>{5, 4, 6, 8}));
  EXPECT_EQ(vpi_iterate(vpiRange, By("top.s")), nullptr);
  EXPECT_EQ(BoundsOf(By("top.b")), (std::vector<int>{0, 1}));
  vpiHandle b0 = vpi_handle_by_index(By("top.b"), 0);
  ASSERT_NE(b0, nullptr);
  EXPECT_EQ(BoundsOf(b0), (std::vector<int>{2, 1}));
}

TEST_F(NetDetailsOfARun, ANetWithTwoUnpackedRangesIsAnArrayNet) {
  Run("module top; wire n [0:2][4:5]; wire [3:0] m [1:0][2:0]; endmodule\n");
  EXPECT_EQ(vpi_get(vpiType, By("top.n")), vpiNetArray);
  EXPECT_EQ(vpi_get(vpiType, By("top.m")), vpiNetArray);
}

TEST_F(NetDetailsOfARun, EachRangeOfANetReportsItsSize) {
  Run("module top; wire [3:0][1:2] p; wire [7:0] a [5:4][6:8]; endmodule\n");
  std::vector<int> sizes;
  for (const char* name : {"top.p", "top.a"}) {
    for (vpiHandle range : ObjectsOf(vpiRange, By(name))) {
      sizes.push_back(vpi_get(vpiSize, range));
    }
  }
  EXPECT_EQ(sizes, (std::vector<int>{4, 2, 2, 3}));
}

TEST_F(NetDetailsOfARun, ANetIsItsOwnSimulatedNet) {
  Run("module leaf(input wire [1:0] p); endmodule\n"
      "module top; wire [1:0] w; wire a [0:1]; leaf u(w); endmodule\n");
  vpiHandle bit = vpi_handle_by_index(By("top.w"), 1);
  ASSERT_NE(bit, nullptr);
  for (vpiHandle net : {By("top.w"), bit, By("top.a"), By("top.u.p")}) {
    ASSERT_NE(net, nullptr);
    EXPECT_EQ(VpiObjectOf(vpi_handle(vpiSimNet, net)), VpiObjectOf(net));
  }
  EXPECT_EQ(vpi_handle(vpiSimNet, By("top.u")), nullptr);
}

TEST_F(NetDetailsOfARun, ANetReportsItsDeclaredDriveStrengths) {
  Run("module top;\n"
      "  wire (highz0, weak1) a = 1'b1;\n"
      "  wire (pull0, strong1) b = 1'b0;\n"
      "  wire (supply0, supply1) c = 1'b0;\n"
      "  wire d;\n"
      "  assign e = 1'b0;\n"
      "endmodule\n");
  EXPECT_EQ(vpi_get(vpiStrength0, By("top.a")), vpiHiZ);
  EXPECT_EQ(vpi_get(vpiStrength1, By("top.a")), vpiWeakDrive);
  EXPECT_EQ(vpi_get(vpiStrength0, By("top.b")), vpiPullDrive);
  EXPECT_EQ(vpi_get(vpiStrength1, By("top.b")), vpiStrongDrive);
  EXPECT_EQ(vpi_get(vpiStrength0, By("top.c")), vpiSupplyDrive);
  EXPECT_EQ(vpi_get(vpiStrength1, By("top.c")), vpiSupplyDrive);
  EXPECT_EQ(vpi_get(vpiStrength0, By("top.d")), 0);
  ASSERT_NE(By("top.e"), nullptr);
  EXPECT_EQ(vpi_get(vpiStrength1, By("top.e")), 0);
}

TEST_F(NetDetailsOfARun, ATriregNetReportsItsChargeStrength) {
  Run("module top; trireg (small) s; trireg (large) l; trireg m; wire w;\n"
      "endmodule\n");
  EXPECT_EQ(vpi_get(vpiChargeStrength, By("top.s")), vpiSmallCharge);
  EXPECT_EQ(vpi_get(vpiChargeStrength, By("top.l")), vpiLargeCharge);
  EXPECT_EQ(vpi_get(vpiChargeStrength, By("top.m")), vpiMediumCharge);
  EXPECT_EQ(vpi_get(vpiChargeStrength, By("top.w")), 0);
  EXPECT_EQ(vpi_get(vpiChargeStrength, By("top")), 0);
}

TEST(NetChargeStrength, ANetStandingForNoRunNetHoldsNoCharge) {
  VpiObject net;
  net.type = vpiNet;
  int charge = -1;
  EXPECT_TRUE(VpiGetNetStrengthProperty(vpiChargeStrength, &net, charge));
  EXPECT_EQ(charge, 0);
}

TEST_F(NetDetailsOfARun, ANetReportsTheScalaredOrVectoredKeyword) {
  Run("module top; wire vectored [3:0] v; wire scalared [3:0] s;\n"
      "  wire [3:0] n;\n"
      "endmodule\n");
  EXPECT_EQ(vpi_get(vpiExplicitVectored, By("top.v")), 1);
  EXPECT_EQ(vpi_get(vpiExplicitScalared, By("top.v")), 0);
  EXPECT_EQ(vpi_get(vpiExplicitScalared, By("top.s")), 1);
  EXPECT_EQ(vpi_get(vpiExplicitVectored, By("top.s")), 0);
  EXPECT_EQ(vpi_get(vpiExplicitScalared, By("top.n")), 0);
  EXPECT_EQ(vpi_get(vpiExplicitVectored, By("top.n")), 0);
}

TEST_F(NetDetailsOfARun, AVectoredNetIsNotExpanded) {
  Run("module top; wire vectored [3:0] v; wire scalared [3:0] s;\n"
      "  wire [3:0] n;\n"
      "endmodule\n");
  EXPECT_EQ(vpi_get(vpiExpanded, By("top.v")), 0);
  vpiHandle bit = vpi_handle_by_index(By("top.v"), 2);
  ASSERT_NE(bit, nullptr);
  EXPECT_EQ(vpi_get(vpiExpanded, bit), 0);
  EXPECT_EQ(vpi_get(vpiExpanded, By("top.s")), 1);
  EXPECT_EQ(vpi_get(vpiExpanded, By("top.n")), 1);
}

TEST_F(NetDetailsOfARun, AMemberOfAStructNetIsAStructUnionMember) {
  Run("module top;\n"
      "  typedef struct packed {\n"
      "    logic a; logic [1:0] b;\n"
      "    union packed { logic [1:0] x; logic [1:0] y; } u;\n"
      "  } s_t;\n"
      "  wire s_t sn;\n"
      "endmodule\n");
  vpiHandle sn = By("top.sn");
  const std::vector<vpiHandle> kMembers = ObjectsOf(vpiMember, sn);
  ASSERT_EQ(kMembers.size(), 3U);
  EXPECT_EQ(vpi_get(vpiStructUnionMember, kMembers[0]), 1);
  EXPECT_EQ(vpi_get(vpiStructUnionMember, kMembers[1]), 1);
  EXPECT_EQ(vpi_get(vpiStructUnionMember, sn), 0);
  EXPECT_EQ(vpi_get(vpiType, kMembers[2]), vpiUnionNet);
  EXPECT_EQ(vpi_get(vpiPacked, kMembers[2]), 1);
  const std::vector<vpiHandle> kInner = ObjectsOf(vpiMember, kMembers[2]);
  ASSERT_EQ(kInner.size(), 2U);
  EXPECT_EQ(vpi_get(vpiStructUnionMember, kInner[0]), 1);
}

TEST_F(NetDetailsOfARun, AnUnpackedStructNetsSizeIsItsMemberCount) {
  Run("module top;\n"
      "  typedef struct { logic a; logic [3:0] b; logic c; } u_t;\n"
      "  typedef struct packed { logic a; logic [1:0] b; } p_t;\n"
      "  typedef union packed { logic [4:0] x; logic [4:0] y; } pu_t;\n"
      "  wire u_t un; wire p_t pn; wire pu_t pu;\n"
      "endmodule\n");
  EXPECT_EQ(vpi_get(vpiSize, By("top.un")), 3);
  EXPECT_EQ(vpi_get(vpiSize, By("top.pn")), 3);
  EXPECT_EQ(vpi_get(vpiPacked, By("top.pn")), 1);
  EXPECT_EQ(vpi_get(vpiType, By("top.pu")), vpiUnionNet);
  EXPECT_EQ(vpi_get(vpiSize, By("top.pu")), 5);
}

TEST_F(NetDetailsOfARun, ANetIsAScalarOrAVectorByItsKind) {
  Run("module top;\n"
      "  typedef struct { logic a; logic b; } u_t;\n"
      "  wire w; wire [3:0] v; wire [0:0] o; wire integer i;\n"
      "  wire [3:0] arr [0:1]; wire u_t un;\n"
      "endmodule\n");
  auto shape = [](vpiHandle net) {
    return std::vector<int>{vpi_get(vpiScalar, net), vpi_get(vpiVector, net)};
  };
  EXPECT_EQ(shape(By("top.w")), (std::vector<int>{1, 0}));
  EXPECT_EQ(shape(By("top.v")), (std::vector<int>{0, 1}));
  EXPECT_EQ(shape(vpi_handle_by_index(By("top.v"), 2)),
            (std::vector<int>{1, 0}));
  EXPECT_EQ(shape(By("top.o")), (std::vector<int>{0, 1}));
  EXPECT_EQ(shape(By("top.i")), (std::vector<int>{0, 1}));
  EXPECT_EQ(shape(By("top.arr")), (std::vector<int>{0, 1}));
  EXPECT_EQ(shape(By("top.un")), (std::vector<int>{0, 0}));
}

TEST_F(NetDetailsOfARun, ANetsParentIsItsLargestArrayNet) {
  Run("module top; wire mda [1:0][1:0][2:3]; endmodule\n");
  vpiHandle mda = By("top.mda");
  vpiHandle sub = vpi_handle_by_index(mda, 1);
  ASSERT_NE(sub, nullptr);
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiParent, sub)), VpiObjectOf(mda));
  vpiHandle subsub = vpi_handle_by_index(sub, 0);
  ASSERT_NE(subsub, nullptr);
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiParent, subsub)), VpiObjectOf(mda));
  vpiHandle element = vpi_handle_by_index(subsub, 3);
  ASSERT_NE(element, nullptr);
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiParent, element)), VpiObjectOf(mda));
}

TEST_F(NetDetailsOfARun, APackedArrayNetReachesItsSubelements) {
  Run("module top;\n"
      "  typedef struct packed { integer i1; logic [1:0][2:3] bvec; } pst;\n"
      "  typedef union packed { logic [3:0] a; logic [3:0] b; } put;\n"
      "  typedef enum logic [1:0] { A, B } et;\n"
      "  wire pst [0:2][6:3] panet1; wire put [1:0] pun; wire et [1:0] en;\n"
      "endmodule\n");
  vpiHandle panet1 = By("top.panet1");
  const std::vector<vpiHandle> kRows = ObjectsOf(vpiElement, panet1);
  ASSERT_EQ(kRows.size(), 3U);
  EXPECT_EQ(vpi_get(vpiType, kRows[0]), vpiPackedArrayNet);
  EXPECT_STREQ(vpi_get_str(vpiName, kRows[0]), "panet1[0]");
  EXPECT_EQ(vpi_get(vpiSize, kRows[0]), 4 * 36);
  const std::vector<vpiHandle> kLeaves = ObjectsOf(vpiElement, kRows[0]);
  ASSERT_EQ(kLeaves.size(), 4U);
  EXPECT_EQ(vpi_get(vpiType, kLeaves[0]), vpiStructNet);
  EXPECT_STREQ(vpi_get_str(vpiName, kLeaves[0]), "panet1[0][6]");
  EXPECT_STREQ(vpi_get_str(vpiName, kLeaves[3]), "panet1[0][3]");
  EXPECT_EQ(vpi_get(vpiSize, kLeaves[0]), 36);
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiParent, kLeaves[0])),
            VpiObjectOf(panet1));
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiParent, kRows[0])), VpiObjectOf(panet1));
  const std::vector<vpiHandle> kUnions = ObjectsOf(vpiElement, By("top.pun"));
  ASSERT_EQ(kUnions.size(), 2U);
  EXPECT_EQ(vpi_get(vpiType, kUnions[0]), vpiUnionNet);
  const std::vector<vpiHandle> kEnums = ObjectsOf(vpiElement, By("top.en"));
  ASSERT_EQ(kEnums.size(), 2U);
  EXPECT_EQ(vpi_get(vpiType, kEnums[0]), vpiEnumNet);
}

TEST_F(NetDetailsOfARun, APackedArrayNetsSubelementsArePackedArrayMembers) {
  Run("module top;\n"
      "  typedef struct packed { integer i1; logic [1:0][2:3] bvec; } pst;\n"
      "  wire pst [0:2][6:3] panet1;\n"
      "endmodule\n");
  vpiHandle panet1 = By("top.panet1");
  const std::vector<vpiHandle> kRows = ObjectsOf(vpiElement, panet1);
  ASSERT_EQ(kRows.size(), 3U);
  const std::vector<vpiHandle> kLeaves = ObjectsOf(vpiElement, kRows[0]);
  ASSERT_EQ(kLeaves.size(), 4U);
  EXPECT_EQ(vpi_get(vpiPackedArrayMember, kRows[0]), 1);
  EXPECT_EQ(vpi_get(vpiPackedArrayMember, kLeaves[0]), 1);
  EXPECT_EQ(vpi_get(vpiPackedArrayMember, panet1), 0);
}

TEST_F(NetDetailsOfARun, APackedArrayNetsStructSubelementHasMemberNets) {
  Run("module top;\n"
      "  typedef struct packed { integer i1; logic [3:0] bvec; } pst;\n"
      "  wire pst [1:0] pn;\n"
      "  assign pn = {32'd7, 4'h9, 32'd5, 4'h3};\n"
      "endmodule\n");
  const std::vector<vpiHandle> kLeaves = ObjectsOf(vpiElement, By("top.pn"));
  ASSERT_EQ(kLeaves.size(), 2U);
  EXPECT_EQ(NamesOf(vpiMember, kLeaves[0]),
            (std::vector<std::string>{"bvec", "i1"}));
  vpiHandle bvec = Named(vpiMember, kLeaves[0], "bvec");
  ASSERT_NE(bvec, nullptr);
  EXPECT_STREQ(vpi_get_str(vpiFullName, bvec), "top.pn[1].bvec");
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiParent, bvec)), VpiObjectOf(kLeaves[0]));
  EXPECT_EQ(IntegerOf(bvec), 9);
  vpiHandle i1 = Named(vpiMember, kLeaves[1], "i1");
  ASSERT_NE(i1, nullptr);
  EXPECT_EQ(IntegerOf(i1), 5);
}

TEST_F(NetDetailsOfARun, ANetDecompilesToItsPrefixedName) {
  Run("module top;\n"
      "  typedef struct packed {\n"
      "    struct packed { logic [3:0] j1; } inner1; logic [3:0] v;\n"
      "  } s_t;\n"
      "  wire s_t str1; wire [7:0] warr1 [1:4]; wire [3:0] w;\n"
      "endmodule\n");
  EXPECT_STREQ(vpi_get_str(vpiDecompile, By("top.w")), "w");
  EXPECT_STREQ(vpi_get_str(vpiDecompile, vpi_handle_by_index(By("top.w"), 2)),
               "w[2]");
  EXPECT_STREQ(
      vpi_get_str(vpiDecompile, vpi_handle_by_index(By("top.warr1"), 2)),
      "warr1[2]");
  EXPECT_STREQ(vpi_get_str(vpiDecompile, By("top.str1.inner1.j1")),
               "str1.inner1.j1");
  EXPECT_STREQ(vpi_get_str(vpiName, By("top.str1.inner1.j1")), "j1");
}

TEST_F(NetDetailsOfARun, APackageStructsPackedArrayNetHasMemberNets) {
  Run("package pk;\n"
      "  typedef struct packed { logic [3:0] a; logic [3:0] b; } ps_t;\n"
      "endpackage\n"
      "module top;\n"
      "  wire pk::ps_t [1:0] pw;\n"
      "  assign pw = 16'h1234;\n"
      "endmodule\n");
  const std::vector<vpiHandle> kLeaves = ObjectsOf(vpiElement, By("top.pw"));
  ASSERT_EQ(kLeaves.size(), 2U);
  EXPECT_EQ(NamesOf(vpiMember, kLeaves[0]),
            (std::vector<std::string>{"a", "b"}));
  EXPECT_EQ(IntegerOf(Named(vpiMember, kLeaves[0], "a")), 1);
  EXPECT_EQ(IntegerOf(Named(vpiMember, kLeaves[1], "b")), 4);
}

TEST_F(NetDetailsOfARun, AnInlineStructsPackedArrayNetHasMemberNets) {
  Run("module top;\n"
      "  wire struct packed { logic [3:0] a; logic [3:0] b; } [1:0] n;\n"
      "  assign n = 16'h1234;\n"
      "endmodule\n");
  vpiHandle n = By("top.n");
  ASSERT_NE(n, nullptr);
  EXPECT_EQ(vpi_get(vpiType, n), vpiPackedArrayNet);
  EXPECT_TRUE(ObjectsOf(vpiMember, n).empty());
  const std::vector<vpiHandle> kLeaves = ObjectsOf(vpiElement, n);
  ASSERT_EQ(kLeaves.size(), 2U);
  EXPECT_EQ(vpi_get(vpiType, kLeaves[0]), vpiStructNet);
  EXPECT_EQ(NamesOf(vpiMember, kLeaves[0]),
            (std::vector<std::string>{"a", "b"}));
  EXPECT_EQ(IntegerOf(Named(vpiMember, kLeaves[0], "a")), 1);
  EXPECT_EQ(IntegerOf(Named(vpiMember, kLeaves[1], "b")), 4);
}

TEST_F(NetDetailsOfARun, AnImplicitlyDeclaredNetReportsImplicitDecl) {
  Run("module top;\n"
      "  assign y = 1'b0;\n"
      "  wire w;\n"
      "endmodule\n");
  EXPECT_EQ(vpi_get(vpiImplicitDecl, By("top.y")), 1);
  EXPECT_EQ(vpi_get(vpiImplicitDecl, By("top.w")), 0);
}

TEST_F(NetDetailsOfARun, AnImplicitNetReportsItsFirstReferencesFileAtLineZero) {
  Run("module top;\n"
      "  assign y = 1'b0;\n"
      "  wire w;\n"
      "endmodule\n");
  vpiHandle y = By("top.y");
  EXPECT_EQ(vpi_get(vpiLineNo, y), 0);
  EXPECT_STREQ(vpi_get_str(vpiFile, y), "<test>");
  EXPECT_EQ(vpi_get(vpiLineNo, By("top.w")), 3);
}

TEST_F(NetDetailsOfARun, AnElementOfATwoDimensionalNetArrayHasItsNetBits) {
  Run("module top; wire [7:0] v [0:1]; wire [7:0] w [1:2][3:5];\n"
      "  assign v[1] = 8'b0000_1000; assign w[2][4] = 8'b0000_1000;\n"
      "  initial $noop; endmodule\n");
  for (const char* name : {"top.v[1]", "top.w[2][4]"}) {
    vpiHandle element = By(name);
    ASSERT_NE(element, nullptr);
    EXPECT_EQ(ObjectsOf(vpiBit, element).size(), 8U);
    vpiHandle bit = vpi_handle_by_index(element, 3);
    ASSERT_NE(bit, nullptr);
    EXPECT_EQ(vpi_get(vpiType, bit), vpiNetBit);
    EXPECT_EQ(IntegerOf(bit), 1);
    EXPECT_EQ(IntegerOf(vpi_handle_by_index(element, 2)), 0);
  }
}

TEST_F(NetDetailsOfARun, AnElementOfATwoDimensionalNetArrayHasItsPackedRange) {
  Run("module top; wire [7:0] v [0:1]; wire [7:0] w [1:2][3:5];\n"
      "endmodule\n");
  for (const char* name : {"top.v[1]", "top.w[2][4]"}) {
    vpiHandle element = By(name);
    ASSERT_NE(element, nullptr);
    EXPECT_EQ(BoundsOf(element), (std::vector<int>{7, 0}));
    EXPECT_EQ(IntegerOf(vpi_handle(vpiLeftRange, element)), 7);
    EXPECT_EQ(IntegerOf(vpi_handle(vpiRightRange, element)), 0);
  }
}

TEST_F(NetDetailsOfARun, AnElementOfATwoDimensionalNetArrayIsANetOfItsType) {
  Run("module top;\n"
      "  typedef struct packed { logic [3:0] a; logic [3:0] b; } st;\n"
      "  typedef union packed { logic [3:0] a; logic [3:0] b; } ut;\n"
      "  typedef enum logic [1:0] { A, B } et;\n"
      "  wire st s1 [0:1]; wire st s2 [0:1][0:1];\n"
      "  wire ut u1 [0:1]; wire ut u2 [0:1][0:1];\n"
      "  wire et e1 [0:1]; wire et e2 [0:1][0:1];\n"
      "  wire integer i1 [0:1]; wire integer i2 [0:1][0:1];\n"
      "  wire time t1 [0:1]; wire time t2 [0:1][0:1];\n"
      "endmodule\n");
  const std::vector<std::pair<const char*, int>> kKinds = {{"s", vpiStructNet},
                                                           {"u", vpiUnionNet},
                                                           {"e", vpiEnumNet},
                                                           {"i", vpiIntegerNet},
                                                           {"t", vpiTimeNet}};
  for (const auto& entry : kKinds) {
    const std::string kName = std::string("top.") + entry.first;
    vpiHandle one = By((kName + "1[1]").c_str());
    vpiHandle two = By((kName + "2[1][0]").c_str());
    ASSERT_NE(one, nullptr);
    ASSERT_NE(two, nullptr);
    EXPECT_EQ(vpi_get(vpiType, one), entry.second);
    EXPECT_EQ(vpi_get(vpiType, two), entry.second);
  }
}

TEST_F(NetDetailsOfARun,
       AnElementOfATwoDimensionalArrayOfPackedArrayNetsHasSubelements) {
  Run("module top;\n"
      "  typedef struct packed { logic [1:0] v; integer i; } st;\n"
      "  wire st [3:0][2:1] one [5:4]; wire st [3:0][2:1] two [5:4][6:8];\n"
      "endmodule\n");
  for (const char* name : {"top.one[5]", "top.two[5][6]"}) {
    vpiHandle element = By(name);
    ASSERT_NE(element, nullptr);
    EXPECT_EQ(vpi_get(vpiType, element), vpiPackedArrayNet);
    const std::vector<vpiHandle> kRows = ObjectsOf(vpiElement, element);
    ASSERT_EQ(kRows.size(), 4U);
    EXPECT_EQ(vpi_get(vpiType, kRows[0]), vpiPackedArrayNet);
    const std::vector<vpiHandle> kLeaves = ObjectsOf(vpiElement, kRows[0]);
    ASSERT_EQ(kLeaves.size(), 2U);
    EXPECT_EQ(vpi_get(vpiType, kLeaves[0]), vpiStructNet);
  }
}

TEST_F(NetDetailsOfARun,
       AnElementOfATwoDimensionalNetArrayReportsTheScalaredOrVectoredKeyword) {
  Run("module top;\n"
      "  wire vectored [3:0] v1 [0:1]; wire vectored [3:0] v2 [0:1][0:1];\n"
      "  wire scalared [3:0] s1 [0:1]; wire scalared [3:0] s2 [0:1][0:1];\n"
      "endmodule\n");
  for (const char* name : {"top.v1[1]", "top.v2[1][0]"}) {
    vpiHandle element = By(name);
    ASSERT_NE(element, nullptr);
    EXPECT_EQ(vpi_get(vpiExplicitVectored, element), 1);
    EXPECT_EQ(vpi_get(vpiExplicitScalared, element), 0);
  }
  for (const char* name : {"top.s1[1]", "top.s2[1][0]"}) {
    vpiHandle element = By(name);
    ASSERT_NE(element, nullptr);
    EXPECT_EQ(vpi_get(vpiExplicitScalared, element), 1);
    EXPECT_EQ(vpi_get(vpiExplicitVectored, element), 0);
  }
}

}  // namespace
}  // namespace delta
