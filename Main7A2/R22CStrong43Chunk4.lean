import Main7A2.R22CQuickData43
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r22c_strong43_256 : ((r22cQuickPairs43.drop 256).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_264 : ((r22cQuickPairs43.drop 264).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_272 : ((r22cQuickPairs43.drop 272).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_280 : ((r22cQuickPairs43.drop 280).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_288 : ((r22cQuickPairs43.drop 288).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_296 : ((r22cQuickPairs43.drop 296).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_304 : ((r22cQuickPairs43.drop 304).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_312 : ((r22cQuickPairs43.drop 312).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
end Main7A2.NearOrbit
