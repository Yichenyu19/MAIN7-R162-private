import Main7A2.R22CPalette43
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r22c_pal43_pair_24 : certCoverZT rows43 false 4 3 {0,5,6} {1,4,5,6} := by decide
theorem r22c_pal43_pair_25 : certCoverZT rows43 false 4 3 {0,5,6} {2,4,5,6} := by decide
theorem r22c_pal43_pair_26 : certCoverZT rows43 false 4 3 {0,5,6} {0,1,3,4} := by decide
theorem r22c_pal43_pair_27 : certCoverZT rows43 false 4 3 {0,5,6} {0,2,3,4} := by decide
theorem r22c_pal43_pair_28 : certCoverZT rows43 false 4 3 {0,5,6} {1,2,3,4} := by decide
theorem r22c_pal43_pair_29 : certCoverZT rows43 false 4 3 {0,5,6} {0,3,4,6} := by decide
theorem r22c_pal43_pair_30 : certCoverZT rows43 false 4 3 {0,5,6} {1,3,4,6} := by decide
theorem r22c_pal43_pair_31 : certCoverZT rows43 false 4 3 {0,5,6} {2,3,4,6} := by decide
end Main7A2.NearOrbit
