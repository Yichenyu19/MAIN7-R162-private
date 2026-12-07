import Main7A2.R22CPalette52
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r22c_pal52_pair_16 : certCoverZT rows52 false 5 2 {0,6} {1,3,4,5,6} := by decide
theorem r22c_pal52_pair_17 : certCoverZT rows52 false 5 2 {0,6} {2,3,4,5,6} := by decide
theorem r22c_pal52_pair_18 : certCoverZT rows52 false 5 2 {2,6} {0,1,2,5,6} := by decide
theorem r22c_pal52_pair_19 : certCoverZT rows52 false 5 2 {2,6} {0,1,2,4,5} := by decide
theorem r22c_pal52_pair_20 : certCoverZT rows52 false 5 2 {2,6} {0,1,4,5,6} := by decide
theorem r22c_pal52_pair_21 : certCoverZT rows52 false 5 2 {2,6} {0,2,4,5,6} := by decide
theorem r22c_pal52_pair_22 : certCoverZT rows52 false 5 2 {2,6} {1,2,4,5,6} := by decide
theorem r22c_pal52_pair_23 : certCoverZT rows52 false 5 2 {2,6} {0,1,3,4,5} := by decide
end Main7A2.NearOrbit
