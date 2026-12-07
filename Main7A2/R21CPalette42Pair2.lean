import Main7A2.R21CPalette42
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21c_pal42_pair_16 : certCoverZT rows42 false 4 2 {0,5,6} {0,1,2,3,4} := by decide
theorem r21c_pal42_pair_17 : certCoverZT rows42 false 4 2 {0,5,6} {0,1,3,4,6} := by decide
theorem r21c_pal42_pair_18 : certCoverZT rows42 false 4 2 {0,5,6} {0,2,3,4,6} := by decide
theorem r21c_pal42_pair_19 : certCoverZT rows42 false 4 2 {0,5,6} {1,2,3,4,6} := by decide
theorem r21c_pal42_pair_20 : certCoverZT rows42 false 4 2 {0,5,6} {0,3,4,5,6} := by decide
theorem r21c_pal42_pair_21 : certCoverZT rows42 false 4 2 {0,5,6} {1,3,4,5,6} := by decide
theorem r21c_pal42_pair_22 : certCoverZT rows42 false 4 2 {0,5,6} {2,3,4,5,6} := by decide
theorem r21c_pal42_pair_23 : certCoverZT rows42 false 4 2 {2,5,6} {0,1,2,5,6} := by decide
end Main7A2.NearOrbit
