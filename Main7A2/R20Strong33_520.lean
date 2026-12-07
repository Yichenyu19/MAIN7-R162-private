import Main7A2.R20QuickStrong
import Main7A2.R20QuickData33
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r20_strong33_520 : ((quickPairs33.drop 520).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
end Main7A2.NearOrbit
