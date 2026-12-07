import Main7A2.R21CQuickData42
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21c_strong42_320 : ((r21cQuickPairs42.drop 320).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_328 : ((r21cQuickPairs42.drop 328).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
end Main7A2.NearOrbit
