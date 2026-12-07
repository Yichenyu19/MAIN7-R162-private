import Main7A2.R21BPalette32
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21b_pal32_pair_16 : certCoverZT rows32 false 3 2 {0,4,5,6} {0,1,2,3,6} := by decide
theorem r21b_pal32_pair_17 : certCoverZT rows32 false 3 2 {0,4,5,6} {0,1,3,5,6} := by decide
theorem r21b_pal32_pair_18 : certCoverZT rows32 false 3 2 {0,4,5,6} {0,2,3,5,6} := by decide
theorem r21b_pal32_pair_19 : certCoverZT rows32 false 3 2 {0,4,5,6} {1,2,3,5,6} := by decide
theorem r21b_pal32_pair_20 : certCoverZT rows32 false 3 2 {0,4,5,6} {0,3,4,5,6} := by decide
theorem r21b_pal32_pair_21 : certCoverZT rows32 false 3 2 {0,4,5,6} {1,3,4,5,6} := by decide
theorem r21b_pal32_pair_22 : certCoverZT rows32 false 3 2 {0,4,5,6} {2,3,4,5,6} := by decide
theorem r21b_pal32_pair_23 : certCoverZT rows32 false 3 2 {2,4,5,6} {0,1,2,5,6} := by decide
end Main7A2.NearOrbit
