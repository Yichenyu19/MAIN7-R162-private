import Main7A2.R21BPalette32
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21b_pal32_pair_24 : certCoverZT rows32 false 3 2 {2,4,5,6} {0,1,4,5,6} := by decide
theorem r21b_pal32_pair_25 : certCoverZT rows32 false 3 2 {2,4,5,6} {0,2,4,5,6} := by decide
theorem r21b_pal32_pair_26 : certCoverZT rows32 false 3 2 {2,4,5,6} {1,2,4,5,6} := by decide
theorem r21b_pal32_pair_27 : certCoverZT rows32 false 3 2 {2,4,5,6} {0,1,2,3,6} := by decide
theorem r21b_pal32_pair_28 : certCoverZT rows32 false 3 2 {2,4,5,6} {0,1,3,5,6} := by decide
theorem r21b_pal32_pair_29 : certCoverZT rows32 false 3 2 {2,4,5,6} {0,2,3,5,6} := by decide
theorem r21b_pal32_pair_30 : certCoverZT rows32 false 3 2 {2,4,5,6} {1,2,3,5,6} := by decide
theorem r21b_pal32_pair_31 : certCoverZT rows32 false 3 2 {2,4,5,6} {0,3,4,5,6} := by decide
end Main7A2.NearOrbit
