import Main7A2.R20QuickStrong
import Main7A2.R20QuickData33
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r20_strong33_64 : ((quickPairs33.drop 64).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_72 : ((quickPairs33.drop 72).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_80 : ((quickPairs33.drop 80).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_88 : ((quickPairs33.drop 88).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_96 : ((quickPairs33.drop 96).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_104 : ((quickPairs33.drop 104).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_112 : ((quickPairs33.drop 112).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_120 : ((quickPairs33.drop 120).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
end Main7A2.NearOrbit
