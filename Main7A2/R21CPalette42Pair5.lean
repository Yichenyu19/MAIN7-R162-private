import Main7A2.R21CPalette42
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21c_pal42_pair_40 : certCoverZT rows42 false 4 2 {4,5,6} {0,1,3,5,6} := by decide
theorem r21c_pal42_pair_41 : certCoverZT rows42 false 4 2 {4,5,6} {0,2,3,5,6} := by decide
theorem r21c_pal42_pair_42 : certCoverZT rows42 false 4 2 {4,5,6} {1,2,3,5,6} := by decide
theorem r21c_pal42_pair_43 : certCoverZT rows42 false 4 2 {4,5,6} {0,3,4,5,6} := by decide
theorem r21c_pal42_pair_44 : certCoverZT rows42 false 4 2 {4,5,6} {1,3,4,5,6} := by decide
theorem r21c_pal42_pair_45 : certCoverZT rows42 false 4 2 {4,5,6} {2,3,4,5,6} := by decide
end Main7A2.NearOrbit
