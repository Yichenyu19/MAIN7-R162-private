import Main7A2.R22CPalette43
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r22c_pal43_pair_32 : certCoverZT rows43 false 4 3 {0,5,6} {3,4,5,6} := by decide
theorem r22c_pal43_pair_33 : certCoverZT rows43 false 4 3 {2,5,6} {0,1,2,6} := by decide
theorem r22c_pal43_pair_34 : certCoverZT rows43 false 4 3 {2,5,6} {0,1,5,6} := by decide
theorem r22c_pal43_pair_35 : certCoverZT rows43 false 4 3 {2,5,6} {0,2,5,6} := by decide
theorem r22c_pal43_pair_36 : certCoverZT rows43 false 4 3 {2,5,6} {1,2,5,6} := by decide
theorem r22c_pal43_pair_37 : certCoverZT rows43 false 4 3 {2,5,6} {0,1,2,4} := by decide
theorem r22c_pal43_pair_38 : certCoverZT rows43 false 4 3 {2,5,6} {0,1,4,6} := by decide
theorem r22c_pal43_pair_39 : certCoverZT rows43 false 4 3 {2,5,6} {0,2,4,6} := by decide
end Main7A2.NearOrbit
