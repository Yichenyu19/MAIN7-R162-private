import Main7A2.R22CPalette43
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r22c_pal43_pair_48 : certCoverZT rows43 false 4 3 {2,5,6} {1,3,4,6} := by decide
theorem r22c_pal43_pair_49 : certCoverZT rows43 false 4 3 {2,5,6} {2,3,4,6} := by decide
theorem r22c_pal43_pair_50 : certCoverZT rows43 false 4 3 {2,5,6} {3,4,5,6} := by decide
theorem r22c_pal43_pair_51 : certCoverZT rows43 false 4 3 {4,5,6} {0,1,2,6} := by decide
theorem r22c_pal43_pair_52 : certCoverZT rows43 false 4 3 {4,5,6} {0,1,5,6} := by decide
theorem r22c_pal43_pair_53 : certCoverZT rows43 false 4 3 {4,5,6} {0,2,5,6} := by decide
theorem r22c_pal43_pair_54 : certCoverZT rows43 false 4 3 {4,5,6} {1,2,5,6} := by decide
theorem r22c_pal43_pair_55 : certCoverZT rows43 false 4 3 {4,5,6} {0,4,5,6} := by decide
end Main7A2.NearOrbit
