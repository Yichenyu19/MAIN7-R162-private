import Main7A2.R22CPalette43
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r22c_pal43_pair_64 : certCoverZT rows43 false 4 3 {4,5,6} {2,3,5,6} := by decide
theorem r22c_pal43_pair_65 : certCoverZT rows43 false 4 3 {4,5,6} {3,4,5,6} := by decide
end Main7A2.NearOrbit
