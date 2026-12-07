import Main7A2.R22CPalette52
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r22c_pal52_pair_32 : certCoverZT rows52 false 5 2 {5,6} {0,2,4,5,6} := by decide
theorem r22c_pal52_pair_33 : certCoverZT rows52 false 5 2 {5,6} {1,2,4,5,6} := by decide
theorem r22c_pal52_pair_34 : certCoverZT rows52 false 5 2 {5,6} {0,1,2,3,4} := by decide
theorem r22c_pal52_pair_35 : certCoverZT rows52 false 5 2 {5,6} {0,1,3,4,6} := by decide
theorem r22c_pal52_pair_36 : certCoverZT rows52 false 5 2 {5,6} {0,2,3,4,6} := by decide
theorem r22c_pal52_pair_37 : certCoverZT rows52 false 5 2 {5,6} {1,2,3,4,6} := by decide
theorem r22c_pal52_pair_38 : certCoverZT rows52 false 5 2 {5,6} {0,3,4,5,6} := by decide
theorem r22c_pal52_pair_39 : certCoverZT rows52 false 5 2 {5,6} {1,3,4,5,6} := by decide
end Main7A2.NearOrbit
