import Main7A2.NearOrbitPalette33
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r20_pal33_pair_16 : certCoverZT rows33 false 3 3 {0,2,5,6} {2,3,4,6} := by decide
theorem r20_pal33_pair_17 : certCoverZT rows33 false 3 3 {0,2,5,6} {3,4,5,6} := by decide
theorem r20_pal33_pair_18 : certCoverZT rows33 false 3 3 {0,4,5,6} {0,1,2,6} := by decide
theorem r20_pal33_pair_19 : certCoverZT rows33 false 3 3 {0,4,5,6} {0,1,5,6} := by decide
theorem r20_pal33_pair_20 : certCoverZT rows33 false 3 3 {0,4,5,6} {0,2,5,6} := by decide
theorem r20_pal33_pair_21 : certCoverZT rows33 false 3 3 {0,4,5,6} {1,2,5,6} := by decide
theorem r20_pal33_pair_22 : certCoverZT rows33 false 3 3 {0,4,5,6} {0,4,5,6} := by decide
theorem r20_pal33_pair_23 : certCoverZT rows33 false 3 3 {0,4,5,6} {1,4,5,6} := by decide
end Main7A2.NearOrbit
