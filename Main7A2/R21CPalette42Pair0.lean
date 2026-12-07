import Main7A2.R21CPalette42
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21c_pal42_pair_0 : certCoverZT rows42 false 4 2 {0,2,6} {0,1,2,5,6} := by decide
theorem r21c_pal42_pair_1 : certCoverZT rows42 false 4 2 {0,2,6} {0,1,2,4,5} := by decide
theorem r21c_pal42_pair_2 : certCoverZT rows42 false 4 2 {0,2,6} {0,1,4,5,6} := by decide
theorem r21c_pal42_pair_3 : certCoverZT rows42 false 4 2 {0,2,6} {0,2,4,5,6} := by decide
theorem r21c_pal42_pair_4 : certCoverZT rows42 false 4 2 {0,2,6} {1,2,4,5,6} := by decide
theorem r21c_pal42_pair_5 : certCoverZT rows42 false 4 2 {0,2,6} {0,1,3,4,5} := by decide
theorem r21c_pal42_pair_6 : certCoverZT rows42 false 4 2 {0,2,6} {0,2,3,4,5} := by decide
theorem r21c_pal42_pair_7 : certCoverZT rows42 false 4 2 {0,2,6} {1,2,3,4,5} := by decide
end Main7A2.NearOrbit
