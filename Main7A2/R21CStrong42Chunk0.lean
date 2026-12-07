import Main7A2.R21CQuickData42
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21c_strong42_0 : ((r21cQuickPairs42.drop 0).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_8 : ((r21cQuickPairs42.drop 8).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_16 : ((r21cQuickPairs42.drop 16).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_24 : ((r21cQuickPairs42.drop 24).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_32 : ((r21cQuickPairs42.drop 32).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_40 : ((r21cQuickPairs42.drop 40).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_48 : ((r21cQuickPairs42.drop 48).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_56 : ((r21cQuickPairs42.drop 56).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
end Main7A2.NearOrbit
