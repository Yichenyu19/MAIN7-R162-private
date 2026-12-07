import Main7A2.R21BPalette32
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21b_pal32_pair_0 : certCoverZT rows32 false 3 2 {0,2,5,6} {0,1,2,5,6} := by decide
theorem r21b_pal32_pair_1 : certCoverZT rows32 false 3 2 {0,2,5,6} {0,1,2,4,6} := by decide
theorem r21b_pal32_pair_2 : certCoverZT rows32 false 3 2 {0,2,5,6} {0,1,4,5,6} := by decide
theorem r21b_pal32_pair_3 : certCoverZT rows32 false 3 2 {0,2,5,6} {0,2,4,5,6} := by decide
theorem r21b_pal32_pair_4 : certCoverZT rows32 false 3 2 {0,2,5,6} {1,2,4,5,6} := by decide
theorem r21b_pal32_pair_5 : certCoverZT rows32 false 3 2 {0,2,5,6} {0,1,2,3,4} := by decide
theorem r21b_pal32_pair_6 : certCoverZT rows32 false 3 2 {0,2,5,6} {0,1,3,4,6} := by decide
theorem r21b_pal32_pair_7 : certCoverZT rows32 false 3 2 {0,2,5,6} {0,2,3,4,6} := by decide
end Main7A2.NearOrbit
