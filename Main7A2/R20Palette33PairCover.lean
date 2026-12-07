import Main7A2.R20Palette33Pair0
import Main7A2.R20Palette33Pair1
import Main7A2.R20Palette33Pair2
import Main7A2.R20Palette33Pair3
import Main7A2.R20Palette33Pair4
import Main7A2.R20Palette33Pair5
import Main7A2.R20Palette33Pair6
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem r20_pal33_pair_cover : ∀ Q ∈ pal33Pairs, certCoverZT rows33 false 3 3 Q.1 Q.2 := by
  intro Q hQ
  simp only [pal33Pairs,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r20_pal33_pair_0
  · exact r20_pal33_pair_1
  · exact r20_pal33_pair_2
  · exact r20_pal33_pair_3
  · exact r20_pal33_pair_4
  · exact r20_pal33_pair_5
  · exact r20_pal33_pair_6
  · exact r20_pal33_pair_7
  · exact r20_pal33_pair_8
  · exact r20_pal33_pair_9
  · exact r20_pal33_pair_10
  · exact r20_pal33_pair_11
  · exact r20_pal33_pair_12
  · exact r20_pal33_pair_13
  · exact r20_pal33_pair_14
  · exact r20_pal33_pair_15
  · exact r20_pal33_pair_16
  · exact r20_pal33_pair_17
  · exact r20_pal33_pair_18
  · exact r20_pal33_pair_19
  · exact r20_pal33_pair_20
  · exact r20_pal33_pair_21
  · exact r20_pal33_pair_22
  · exact r20_pal33_pair_23
  · exact r20_pal33_pair_24
  · exact r20_pal33_pair_25
  · exact r20_pal33_pair_26
  · exact r20_pal33_pair_27
  · exact r20_pal33_pair_28
  · exact r20_pal33_pair_29
  · exact r20_pal33_pair_30
  · exact r20_pal33_pair_31
  · exact r20_pal33_pair_32
  · exact r20_pal33_pair_33
  · exact r20_pal33_pair_34
  · exact r20_pal33_pair_35
  · exact r20_pal33_pair_36
  · exact r20_pal33_pair_37
  · exact r20_pal33_pair_38
  · exact r20_pal33_pair_39
  · exact r20_pal33_pair_40
  · exact r20_pal33_pair_41
  · exact r20_pal33_pair_42
  · exact r20_pal33_pair_43
  · exact r20_pal33_pair_44
  · exact r20_pal33_pair_45
  · exact r20_pal33_pair_46
  · exact r20_pal33_pair_47
  · exact r20_pal33_pair_48
  · exact r20_pal33_pair_49
  · exact r20_pal33_pair_50
  · exact r20_pal33_pair_51
  · exact r20_pal33_pair_52
  · exact r20_pal33_pair_53
  · exact r20_pal33_pair_54
  · exact r20_pal33_pair_55
end Main7A2.NearOrbit
