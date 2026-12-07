import Main7A2.R21BPalette32Pair0
import Main7A2.R21BPalette32Pair1
import Main7A2.R21BPalette32Pair2
import Main7A2.R21BPalette32Pair3
import Main7A2.R21BPalette32Pair4
import Main7A2.R21BPalette32Pair5
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem r21b_pal32_pair_cover : ∀ Q ∈ r21bPal32Pairs, certCoverZT rows32 false 3 2 Q.1 Q.2 := by
  intro Q hQ
  simp only [r21bPal32Pairs,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r21b_pal32_pair_0
  · exact r21b_pal32_pair_1
  · exact r21b_pal32_pair_2
  · exact r21b_pal32_pair_3
  · exact r21b_pal32_pair_4
  · exact r21b_pal32_pair_5
  · exact r21b_pal32_pair_6
  · exact r21b_pal32_pair_7
  · exact r21b_pal32_pair_8
  · exact r21b_pal32_pair_9
  · exact r21b_pal32_pair_10
  · exact r21b_pal32_pair_11
  · exact r21b_pal32_pair_12
  · exact r21b_pal32_pair_13
  · exact r21b_pal32_pair_14
  · exact r21b_pal32_pair_15
  · exact r21b_pal32_pair_16
  · exact r21b_pal32_pair_17
  · exact r21b_pal32_pair_18
  · exact r21b_pal32_pair_19
  · exact r21b_pal32_pair_20
  · exact r21b_pal32_pair_21
  · exact r21b_pal32_pair_22
  · exact r21b_pal32_pair_23
  · exact r21b_pal32_pair_24
  · exact r21b_pal32_pair_25
  · exact r21b_pal32_pair_26
  · exact r21b_pal32_pair_27
  · exact r21b_pal32_pair_28
  · exact r21b_pal32_pair_29
  · exact r21b_pal32_pair_30
  · exact r21b_pal32_pair_31
  · exact r21b_pal32_pair_32
  · exact r21b_pal32_pair_33
  · exact r21b_pal32_pair_34
  · exact r21b_pal32_pair_35
  · exact r21b_pal32_pair_36
  · exact r21b_pal32_pair_37
  · exact r21b_pal32_pair_38
  · exact r21b_pal32_pair_39
  · exact r21b_pal32_pair_40
end Main7A2.NearOrbit
#print axioms Main7A2.NearOrbit.r21b_pal32_pair_cover
