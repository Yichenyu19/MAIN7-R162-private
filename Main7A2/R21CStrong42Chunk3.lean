import Main7A2.R21CQuickData42
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21c_strong42_192 : ((r21cQuickPairs42.drop 192).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_200 : ((r21cQuickPairs42.drop 200).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_208 : ((r21cQuickPairs42.drop 208).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_216 : ((r21cQuickPairs42.drop 216).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_224 : ((r21cQuickPairs42.drop 224).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_232 : ((r21cQuickPairs42.drop 232).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_240 : ((r21cQuickPairs42.drop 240).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_248 : ((r21cQuickPairs42.drop 248).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
end Main7A2.NearOrbit
