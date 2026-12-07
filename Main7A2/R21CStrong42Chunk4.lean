import Main7A2.R21CQuickData42
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21c_strong42_256 : ((r21cQuickPairs42.drop 256).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_264 : ((r21cQuickPairs42.drop 264).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_272 : ((r21cQuickPairs42.drop 272).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_280 : ((r21cQuickPairs42.drop 280).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_288 : ((r21cQuickPairs42.drop 288).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_296 : ((r21cQuickPairs42.drop 296).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_304 : ((r21cQuickPairs42.drop 304).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
theorem r21c_strong42_312 : ((r21cQuickPairs42.drop 312).take 8).all (quickStrongCheck rows42 false 4 2) = true := by decide
end Main7A2.NearOrbit
