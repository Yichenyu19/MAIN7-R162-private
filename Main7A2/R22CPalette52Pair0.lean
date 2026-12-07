import Main7A2.R22CPalette52
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r22c_pal52_pair_0 : certCoverZT rows52 false 5 2 {0,2} {0,1,2,5,6} := by decide
theorem r22c_pal52_pair_1 : certCoverZT rows52 false 5 2 {0,2} {0,1,4,5,6} := by decide
theorem r22c_pal52_pair_2 : certCoverZT rows52 false 5 2 {0,2} {0,2,4,5,6} := by decide
theorem r22c_pal52_pair_3 : certCoverZT rows52 false 5 2 {0,2} {1,2,4,5,6} := by decide
theorem r22c_pal52_pair_4 : certCoverZT rows52 false 5 2 {0,2} {0,3,4,5,6} := by decide
theorem r22c_pal52_pair_5 : certCoverZT rows52 false 5 2 {0,2} {1,3,4,5,6} := by decide
theorem r22c_pal52_pair_6 : certCoverZT rows52 false 5 2 {0,2} {2,3,4,5,6} := by decide
theorem r22c_pal52_pair_7 : certCoverZT rows52 false 5 2 {0,6} {0,1,2,5,6} := by decide
end Main7A2.NearOrbit
