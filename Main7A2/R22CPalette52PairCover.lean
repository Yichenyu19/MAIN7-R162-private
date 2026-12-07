import Main7A2.R22CPalette52Pair0
import Main7A2.R22CPalette52Pair1
import Main7A2.R22CPalette52Pair2
import Main7A2.R22CPalette52Pair3
import Main7A2.R22CPalette52Pair4
import Main7A2.R22CPalette52Pair5
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem r22c_pal52_pair_cover : ∀ Q ∈ r22cPal52Pairs, certCoverZT rows52 false 5 2 Q.1 Q.2 := by
  intro Q hQ
  simp only [r22cPal52Pairs,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r22c_pal52_pair_0
  · exact r22c_pal52_pair_1
  · exact r22c_pal52_pair_2
  · exact r22c_pal52_pair_3
  · exact r22c_pal52_pair_4
  · exact r22c_pal52_pair_5
  · exact r22c_pal52_pair_6
  · exact r22c_pal52_pair_7
  · exact r22c_pal52_pair_8
  · exact r22c_pal52_pair_9
  · exact r22c_pal52_pair_10
  · exact r22c_pal52_pair_11
  · exact r22c_pal52_pair_12
  · exact r22c_pal52_pair_13
  · exact r22c_pal52_pair_14
  · exact r22c_pal52_pair_15
  · exact r22c_pal52_pair_16
  · exact r22c_pal52_pair_17
  · exact r22c_pal52_pair_18
  · exact r22c_pal52_pair_19
  · exact r22c_pal52_pair_20
  · exact r22c_pal52_pair_21
  · exact r22c_pal52_pair_22
  · exact r22c_pal52_pair_23
  · exact r22c_pal52_pair_24
  · exact r22c_pal52_pair_25
  · exact r22c_pal52_pair_26
  · exact r22c_pal52_pair_27
  · exact r22c_pal52_pair_28
  · exact r22c_pal52_pair_29
  · exact r22c_pal52_pair_30
  · exact r22c_pal52_pair_31
  · exact r22c_pal52_pair_32
  · exact r22c_pal52_pair_33
  · exact r22c_pal52_pair_34
  · exact r22c_pal52_pair_35
  · exact r22c_pal52_pair_36
  · exact r22c_pal52_pair_37
  · exact r22c_pal52_pair_38
  · exact r22c_pal52_pair_39
  · exact r22c_pal52_pair_40
end Main7A2.NearOrbit
#print axioms Main7A2.NearOrbit.r22c_pal52_pair_cover
