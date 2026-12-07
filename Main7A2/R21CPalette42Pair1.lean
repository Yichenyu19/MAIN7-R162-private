import Main7A2.R21CPalette42
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21c_pal42_pair_8 : certCoverZT rows42 false 4 2 {0,2,6} {0,3,4,5,6} := by decide
theorem r21c_pal42_pair_9 : certCoverZT rows42 false 4 2 {0,2,6} {1,3,4,5,6} := by decide
theorem r21c_pal42_pair_10 : certCoverZT rows42 false 4 2 {0,2,6} {2,3,4,5,6} := by decide
theorem r21c_pal42_pair_11 : certCoverZT rows42 false 4 2 {0,5,6} {0,1,2,5,6} := by decide
theorem r21c_pal42_pair_12 : certCoverZT rows42 false 4 2 {0,5,6} {0,1,2,4,6} := by decide
theorem r21c_pal42_pair_13 : certCoverZT rows42 false 4 2 {0,5,6} {0,1,4,5,6} := by decide
theorem r21c_pal42_pair_14 : certCoverZT rows42 false 4 2 {0,5,6} {0,2,4,5,6} := by decide
theorem r21c_pal42_pair_15 : certCoverZT rows42 false 4 2 {0,5,6} {1,2,4,5,6} := by decide
end Main7A2.NearOrbit
