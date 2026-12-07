import Main7A2.NearOrbitPalette33
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r20_pal33_pair_24 : certCoverZT rows33 false 3 3 {0,4,5,6} {2,4,5,6} := by decide
theorem r20_pal33_pair_25 : certCoverZT rows33 false 3 3 {0,4,5,6} {0,1,2,3} := by decide
theorem r20_pal33_pair_26 : certCoverZT rows33 false 3 3 {0,4,5,6} {0,1,3,6} := by decide
theorem r20_pal33_pair_27 : certCoverZT rows33 false 3 3 {0,4,5,6} {0,2,3,6} := by decide
theorem r20_pal33_pair_28 : certCoverZT rows33 false 3 3 {0,4,5,6} {1,2,3,6} := by decide
theorem r20_pal33_pair_29 : certCoverZT rows33 false 3 3 {0,4,5,6} {0,3,5,6} := by decide
theorem r20_pal33_pair_30 : certCoverZT rows33 false 3 3 {0,4,5,6} {1,3,5,6} := by decide
theorem r20_pal33_pair_31 : certCoverZT rows33 false 3 3 {0,4,5,6} {2,3,5,6} := by decide
end Main7A2.NearOrbit
