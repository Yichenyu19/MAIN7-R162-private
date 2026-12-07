import Main7A2.R22CPalette43Pair0
import Main7A2.R22CPalette43Pair1
import Main7A2.R22CPalette43Pair2
import Main7A2.R22CPalette43Pair3
import Main7A2.R22CPalette43Pair4
import Main7A2.R22CPalette43Pair5
import Main7A2.R22CPalette43Pair6
import Main7A2.R22CPalette43Pair7
import Main7A2.R22CPalette43Pair8
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem r22c_pal43_pair_cover : ∀ Q ∈ r22cPal43Pairs, certCoverZT rows43 false 4 3 Q.1 Q.2 := by
  intro Q hQ
  simp only [r22cPal43Pairs,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r22c_pal43_pair_0
  · exact r22c_pal43_pair_1
  · exact r22c_pal43_pair_2
  · exact r22c_pal43_pair_3
  · exact r22c_pal43_pair_4
  · exact r22c_pal43_pair_5
  · exact r22c_pal43_pair_6
  · exact r22c_pal43_pair_7
  · exact r22c_pal43_pair_8
  · exact r22c_pal43_pair_9
  · exact r22c_pal43_pair_10
  · exact r22c_pal43_pair_11
  · exact r22c_pal43_pair_12
  · exact r22c_pal43_pair_13
  · exact r22c_pal43_pair_14
  · exact r22c_pal43_pair_15
  · exact r22c_pal43_pair_16
  · exact r22c_pal43_pair_17
  · exact r22c_pal43_pair_18
  · exact r22c_pal43_pair_19
  · exact r22c_pal43_pair_20
  · exact r22c_pal43_pair_21
  · exact r22c_pal43_pair_22
  · exact r22c_pal43_pair_23
  · exact r22c_pal43_pair_24
  · exact r22c_pal43_pair_25
  · exact r22c_pal43_pair_26
  · exact r22c_pal43_pair_27
  · exact r22c_pal43_pair_28
  · exact r22c_pal43_pair_29
  · exact r22c_pal43_pair_30
  · exact r22c_pal43_pair_31
  · exact r22c_pal43_pair_32
  · exact r22c_pal43_pair_33
  · exact r22c_pal43_pair_34
  · exact r22c_pal43_pair_35
  · exact r22c_pal43_pair_36
  · exact r22c_pal43_pair_37
  · exact r22c_pal43_pair_38
  · exact r22c_pal43_pair_39
  · exact r22c_pal43_pair_40
  · exact r22c_pal43_pair_41
  · exact r22c_pal43_pair_42
  · exact r22c_pal43_pair_43
  · exact r22c_pal43_pair_44
  · exact r22c_pal43_pair_45
  · exact r22c_pal43_pair_46
  · exact r22c_pal43_pair_47
  · exact r22c_pal43_pair_48
  · exact r22c_pal43_pair_49
  · exact r22c_pal43_pair_50
  · exact r22c_pal43_pair_51
  · exact r22c_pal43_pair_52
  · exact r22c_pal43_pair_53
  · exact r22c_pal43_pair_54
  · exact r22c_pal43_pair_55
  · exact r22c_pal43_pair_56
  · exact r22c_pal43_pair_57
  · exact r22c_pal43_pair_58
  · exact r22c_pal43_pair_59
  · exact r22c_pal43_pair_60
  · exact r22c_pal43_pair_61
  · exact r22c_pal43_pair_62
  · exact r22c_pal43_pair_63
  · exact r22c_pal43_pair_64
  · exact r22c_pal43_pair_65
end Main7A2.NearOrbit
#print axioms Main7A2.NearOrbit.r22c_pal43_pair_cover
