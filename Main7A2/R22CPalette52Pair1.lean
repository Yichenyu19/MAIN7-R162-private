import Main7A2.R22CPalette52
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r22c_pal52_pair_8 : certCoverZT rows52 false 5 2 {0,6} {0,1,2,4,5} := by decide
theorem r22c_pal52_pair_9 : certCoverZT rows52 false 5 2 {0,6} {0,1,4,5,6} := by decide
theorem r22c_pal52_pair_10 : certCoverZT rows52 false 5 2 {0,6} {0,2,4,5,6} := by decide
theorem r22c_pal52_pair_11 : certCoverZT rows52 false 5 2 {0,6} {1,2,4,5,6} := by decide
theorem r22c_pal52_pair_12 : certCoverZT rows52 false 5 2 {0,6} {0,1,3,4,5} := by decide
theorem r22c_pal52_pair_13 : certCoverZT rows52 false 5 2 {0,6} {0,2,3,4,5} := by decide
theorem r22c_pal52_pair_14 : certCoverZT rows52 false 5 2 {0,6} {1,2,3,4,5} := by decide
theorem r22c_pal52_pair_15 : certCoverZT rows52 false 5 2 {0,6} {0,3,4,5,6} := by decide
end Main7A2.NearOrbit
