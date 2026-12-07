import Main7A2.R21CQuickData42
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21c_strong42_128 : ((r21cQuickPairs42.drop 128).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_136 : ((r21cQuickPairs42.drop 136).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_144 : ((r21cQuickPairs42.drop 144).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_152 : ((r21cQuickPairs42.drop 152).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_160 : ((r21cQuickPairs42.drop 160).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_168 : ((r21cQuickPairs42.drop 168).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_176 : ((r21cQuickPairs42.drop 176).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_184 : ((r21cQuickPairs42.drop 184).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
end Main7A2.NearOrbit
