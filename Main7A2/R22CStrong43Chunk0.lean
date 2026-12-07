import Main7A2.R22CQuickData43
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r22c_strong43_0 : ((r22cQuickPairs43.drop 0).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_8 : ((r22cQuickPairs43.drop 8).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_16 : ((r22cQuickPairs43.drop 16).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_24 : ((r22cQuickPairs43.drop 24).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_32 : ((r22cQuickPairs43.drop 32).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_40 : ((r22cQuickPairs43.drop 40).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_48 : ((r22cQuickPairs43.drop 48).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
theorem r22c_strong43_56 : ((r22cQuickPairs43.drop 56).take 8).all (quickStrongCheck rows43 false 4 3) = true := by decide
end Main7A2.NearOrbit
