import Main7A2.R20QuickStrong
import Main7A2.R20QuickData33
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r20_strong33_0 : ((quickPairs33.drop 0).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_8 : ((quickPairs33.drop 8).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_16 : ((quickPairs33.drop 16).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_24 : ((quickPairs33.drop 24).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_32 : ((quickPairs33.drop 32).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_40 : ((quickPairs33.drop 40).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_48 : ((quickPairs33.drop 48).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_56 : ((quickPairs33.drop 56).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
end Main7A2.NearOrbit
