import Main7A2.R21CPalette42
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21c_pal42_pair_24 : certCoverZT rows42 false 4 2 {2,5,6} {0,1,2,4,6} := by decide
theorem r21c_pal42_pair_25 : certCoverZT rows42 false 4 2 {2,5,6} {0,1,4,5,6} := by decide
theorem r21c_pal42_pair_26 : certCoverZT rows42 false 4 2 {2,5,6} {0,2,4,5,6} := by decide
theorem r21c_pal42_pair_27 : certCoverZT rows42 false 4 2 {2,5,6} {1,2,4,5,6} := by decide
theorem r21c_pal42_pair_28 : certCoverZT rows42 false 4 2 {2,5,6} {0,1,2,3,4} := by decide
theorem r21c_pal42_pair_29 : certCoverZT rows42 false 4 2 {2,5,6} {0,1,3,4,6} := by decide
theorem r21c_pal42_pair_30 : certCoverZT rows42 false 4 2 {2,5,6} {0,2,3,4,6} := by decide
theorem r21c_pal42_pair_31 : certCoverZT rows42 false 4 2 {2,5,6} {1,2,3,4,6} := by decide
end Main7A2.NearOrbit
