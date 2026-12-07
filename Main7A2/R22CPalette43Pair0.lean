import Main7A2.R22CPalette43
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r22c_pal43_pair_0 : certCoverZT rows43 false 4 3 {0,2,6} {0,1,2,6} := by decide
theorem r22c_pal43_pair_1 : certCoverZT rows43 false 4 3 {0,2,6} {0,1,2,5} := by decide
theorem r22c_pal43_pair_2 : certCoverZT rows43 false 4 3 {0,2,6} {0,1,5,6} := by decide
theorem r22c_pal43_pair_3 : certCoverZT rows43 false 4 3 {0,2,6} {0,2,5,6} := by decide
theorem r22c_pal43_pair_4 : certCoverZT rows43 false 4 3 {0,2,6} {1,2,5,6} := by decide
theorem r22c_pal43_pair_5 : certCoverZT rows43 false 4 3 {0,2,6} {0,1,4,5} := by decide
theorem r22c_pal43_pair_6 : certCoverZT rows43 false 4 3 {0,2,6} {0,2,4,5} := by decide
theorem r22c_pal43_pair_7 : certCoverZT rows43 false 4 3 {0,2,6} {1,2,4,5} := by decide
end Main7A2.NearOrbit
