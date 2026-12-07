import Main7A2.R22CPalette43
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r22c_pal43_pair_8 : certCoverZT rows43 false 4 3 {0,2,6} {0,4,5,6} := by decide
theorem r22c_pal43_pair_9 : certCoverZT rows43 false 4 3 {0,2,6} {1,4,5,6} := by decide
theorem r22c_pal43_pair_10 : certCoverZT rows43 false 4 3 {0,2,6} {2,4,5,6} := by decide
theorem r22c_pal43_pair_11 : certCoverZT rows43 false 4 3 {0,2,6} {0,3,4,5} := by decide
theorem r22c_pal43_pair_12 : certCoverZT rows43 false 4 3 {0,2,6} {1,3,4,5} := by decide
theorem r22c_pal43_pair_13 : certCoverZT rows43 false 4 3 {0,2,6} {2,3,4,5} := by decide
theorem r22c_pal43_pair_14 : certCoverZT rows43 false 4 3 {0,2,6} {3,4,5,6} := by decide
theorem r22c_pal43_pair_15 : certCoverZT rows43 false 4 3 {0,5,6} {0,1,2,6} := by decide
end Main7A2.NearOrbit
