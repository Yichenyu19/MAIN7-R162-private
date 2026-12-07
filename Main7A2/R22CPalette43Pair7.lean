import Main7A2.R22CPalette43
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r22c_pal43_pair_56 : certCoverZT rows43 false 4 3 {4,5,6} {1,4,5,6} := by decide
theorem r22c_pal43_pair_57 : certCoverZT rows43 false 4 3 {4,5,6} {2,4,5,6} := by decide
theorem r22c_pal43_pair_58 : certCoverZT rows43 false 4 3 {4,5,6} {0,1,2,3} := by decide
theorem r22c_pal43_pair_59 : certCoverZT rows43 false 4 3 {4,5,6} {0,1,3,6} := by decide
theorem r22c_pal43_pair_60 : certCoverZT rows43 false 4 3 {4,5,6} {0,2,3,6} := by decide
theorem r22c_pal43_pair_61 : certCoverZT rows43 false 4 3 {4,5,6} {1,2,3,6} := by decide
theorem r22c_pal43_pair_62 : certCoverZT rows43 false 4 3 {4,5,6} {0,3,5,6} := by decide
theorem r22c_pal43_pair_63 : certCoverZT rows43 false 4 3 {4,5,6} {1,3,5,6} := by decide
end Main7A2.NearOrbit
