import Main7A2.R21BPalette32
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21b_pal32_pair_32 : certCoverZT rows32 false 3 2 {2,4,5,6} {1,3,4,5,6} := by decide
theorem r21b_pal32_pair_33 : certCoverZT rows32 false 3 2 {2,4,5,6} {2,3,4,5,6} := by decide
theorem r21b_pal32_pair_34 : certCoverZT rows32 false 3 2 {3,4,5,6} {0,1,2,5,6} := by decide
theorem r21b_pal32_pair_35 : certCoverZT rows32 false 3 2 {3,4,5,6} {0,1,4,5,6} := by decide
theorem r21b_pal32_pair_36 : certCoverZT rows32 false 3 2 {3,4,5,6} {0,2,4,5,6} := by decide
theorem r21b_pal32_pair_37 : certCoverZT rows32 false 3 2 {3,4,5,6} {1,2,4,5,6} := by decide
theorem r21b_pal32_pair_38 : certCoverZT rows32 false 3 2 {3,4,5,6} {0,3,4,5,6} := by decide
theorem r21b_pal32_pair_39 : certCoverZT rows32 false 3 2 {3,4,5,6} {1,3,4,5,6} := by decide
end Main7A2.NearOrbit
