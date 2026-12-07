import Main7A2.R22CQuickData43
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r22c_strong43_512 : ((r22cQuickPairs43.drop 512).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_520 : ((r22cQuickPairs43.drop 520).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_528 : ((r22cQuickPairs43.drop 528).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_536 : ((r22cQuickPairs43.drop 536).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_544 : ((r22cQuickPairs43.drop 544).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_552 : ((r22cQuickPairs43.drop 552).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_560 : ((r22cQuickPairs43.drop 560).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_568 : ((r22cQuickPairs43.drop 568).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
end Main7A2.NearOrbit
