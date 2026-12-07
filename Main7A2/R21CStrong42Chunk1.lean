import Main7A2.R21CQuickData42
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21c_strong42_64 : ((r21cQuickPairs42.drop 64).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_72 : ((r21cQuickPairs42.drop 72).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_80 : ((r21cQuickPairs42.drop 80).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_88 : ((r21cQuickPairs42.drop 88).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_96 : ((r21cQuickPairs42.drop 96).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_104 : ((r21cQuickPairs42.drop 104).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_112 : ((r21cQuickPairs42.drop 112).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_120 : ((r21cQuickPairs42.drop 120).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
end Main7A2.NearOrbit
