import Main7A2.R21CPalette42Pair0
import Main7A2.R21CPalette42Pair1
import Main7A2.R21CPalette42Pair2
import Main7A2.R21CPalette42Pair3
import Main7A2.R21CPalette42Pair4
import Main7A2.R21CPalette42Pair5
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem r21c_pal42_pair_cover : ∀ Q ∈ r21cPal42Pairs, certCoverZT rows42 false 4 2 Q.1 Q.2 := by
  intro Q hQ
  simp only [r21cPal42Pairs,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r21c_pal42_pair_0
  · exact r21c_pal42_pair_1
  · exact r21c_pal42_pair_2
  · exact r21c_pal42_pair_3
  · exact r21c_pal42_pair_4
  · exact r21c_pal42_pair_5
  · exact r21c_pal42_pair_6
  · exact r21c_pal42_pair_7
  · exact r21c_pal42_pair_8
  · exact r21c_pal42_pair_9
  · exact r21c_pal42_pair_10
  · exact r21c_pal42_pair_11
  · exact r21c_pal42_pair_12
  · exact r21c_pal42_pair_13
  · exact r21c_pal42_pair_14
  · exact r21c_pal42_pair_15
  · exact r21c_pal42_pair_16
  · exact r21c_pal42_pair_17
  · exact r21c_pal42_pair_18
  · exact r21c_pal42_pair_19
  · exact r21c_pal42_pair_20
  · exact r21c_pal42_pair_21
  · exact r21c_pal42_pair_22
  · exact r21c_pal42_pair_23
  · exact r21c_pal42_pair_24
  · exact r21c_pal42_pair_25
  · exact r21c_pal42_pair_26
  · exact r21c_pal42_pair_27
  · exact r21c_pal42_pair_28
  · exact r21c_pal42_pair_29
  · exact r21c_pal42_pair_30
  · exact r21c_pal42_pair_31
  · exact r21c_pal42_pair_32
  · exact r21c_pal42_pair_33
  · exact r21c_pal42_pair_34
  · exact r21c_pal42_pair_35
  · exact r21c_pal42_pair_36
  · exact r21c_pal42_pair_37
  · exact r21c_pal42_pair_38
  · exact r21c_pal42_pair_39
  · exact r21c_pal42_pair_40
  · exact r21c_pal42_pair_41
  · exact r21c_pal42_pair_42
  · exact r21c_pal42_pair_43
  · exact r21c_pal42_pair_44
  · exact r21c_pal42_pair_45
end Main7A2.NearOrbit
#print axioms Main7A2.NearOrbit.r21c_pal42_pair_cover
