import Main7A2.R21CPalette42
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21c_pal42_pair_32 : certCoverZT rows42 false 4 2 {2,5,6} {0,3,4,5,6} := by decide
theorem r21c_pal42_pair_33 : certCoverZT rows42 false 4 2 {2,5,6} {1,3,4,5,6} := by decide
theorem r21c_pal42_pair_34 : certCoverZT rows42 false 4 2 {2,5,6} {2,3,4,5,6} := by decide
theorem r21c_pal42_pair_35 : certCoverZT rows42 false 4 2 {4,5,6} {0,1,2,5,6} := by decide
theorem r21c_pal42_pair_36 : certCoverZT rows42 false 4 2 {4,5,6} {0,1,4,5,6} := by decide
theorem r21c_pal42_pair_37 : certCoverZT rows42 false 4 2 {4,5,6} {0,2,4,5,6} := by decide
theorem r21c_pal42_pair_38 : certCoverZT rows42 false 4 2 {4,5,6} {1,2,4,5,6} := by decide
theorem r21c_pal42_pair_39 : certCoverZT rows42 false 4 2 {4,5,6} {0,1,2,3,6} := by decide
end Main7A2.NearOrbit
