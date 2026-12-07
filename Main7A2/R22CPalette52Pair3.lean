import Main7A2.R22CPalette52
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r22c_pal52_pair_24 : certCoverZT rows52 false 5 2 {2,6} {0,2,3,4,5} := by decide
theorem r22c_pal52_pair_25 : certCoverZT rows52 false 5 2 {2,6} {1,2,3,4,5} := by decide
theorem r22c_pal52_pair_26 : certCoverZT rows52 false 5 2 {2,6} {0,3,4,5,6} := by decide
theorem r22c_pal52_pair_27 : certCoverZT rows52 false 5 2 {2,6} {1,3,4,5,6} := by decide
theorem r22c_pal52_pair_28 : certCoverZT rows52 false 5 2 {2,6} {2,3,4,5,6} := by decide
theorem r22c_pal52_pair_29 : certCoverZT rows52 false 5 2 {5,6} {0,1,2,5,6} := by decide
theorem r22c_pal52_pair_30 : certCoverZT rows52 false 5 2 {5,6} {0,1,2,4,6} := by decide
theorem r22c_pal52_pair_31 : certCoverZT rows52 false 5 2 {5,6} {0,1,4,5,6} := by decide
end Main7A2.NearOrbit
