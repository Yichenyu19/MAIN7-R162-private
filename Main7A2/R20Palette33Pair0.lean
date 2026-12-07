import Main7A2.NearOrbitPalette33
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r20_pal33_pair_0 : certCoverZT rows33 false 3 3 {0,2,5,6} {0,1,2,6} := by decide
theorem r20_pal33_pair_1 : certCoverZT rows33 false 3 3 {0,2,5,6} {0,1,5,6} := by decide
theorem r20_pal33_pair_2 : certCoverZT rows33 false 3 3 {0,2,5,6} {0,2,5,6} := by decide
theorem r20_pal33_pair_3 : certCoverZT rows33 false 3 3 {0,2,5,6} {1,2,5,6} := by decide
theorem r20_pal33_pair_4 : certCoverZT rows33 false 3 3 {0,2,5,6} {0,1,2,4} := by decide
theorem r20_pal33_pair_5 : certCoverZT rows33 false 3 3 {0,2,5,6} {0,1,4,6} := by decide
theorem r20_pal33_pair_6 : certCoverZT rows33 false 3 3 {0,2,5,6} {0,2,4,6} := by decide
theorem r20_pal33_pair_7 : certCoverZT rows33 false 3 3 {0,2,5,6} {1,2,4,6} := by decide
end Main7A2.NearOrbit
