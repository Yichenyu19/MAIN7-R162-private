import Main7A2.NearOrbitPalette33
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r20_pal33_pair_32 : certCoverZT rows33 false 3 3 {0,4,5,6} {3,4,5,6} := by decide
theorem r20_pal33_pair_33 : certCoverZT rows33 false 3 3 {2,4,5,6} {0,1,2,6} := by decide
theorem r20_pal33_pair_34 : certCoverZT rows33 false 3 3 {2,4,5,6} {0,1,5,6} := by decide
theorem r20_pal33_pair_35 : certCoverZT rows33 false 3 3 {2,4,5,6} {0,2,5,6} := by decide
theorem r20_pal33_pair_36 : certCoverZT rows33 false 3 3 {2,4,5,6} {1,2,5,6} := by decide
theorem r20_pal33_pair_37 : certCoverZT rows33 false 3 3 {2,4,5,6} {0,4,5,6} := by decide
theorem r20_pal33_pair_38 : certCoverZT rows33 false 3 3 {2,4,5,6} {1,4,5,6} := by decide
theorem r20_pal33_pair_39 : certCoverZT rows33 false 3 3 {2,4,5,6} {2,4,5,6} := by decide
end Main7A2.NearOrbit
