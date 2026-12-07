import Main7A2.NearOrbitSameChecker
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def sameZs : List (Finset C) := [{0,2,3,4},{0,2,3,5},{0,2,4,5},{0,3,4,5},{2,3,4,5},{0,2,3,6},{0,2,4,6},{0,3,4,6},{2,3,4,6},{0,2,5,6},{0,3,5,6},{2,3,5,6},{0,4,5,6},{2,4,5,6},{3,4,5,6}]
theorem same_z_coverage : ∀ Z ∈ (univ : Finset C).powerset, Z.card = 4 → (1 : C) ∉ Z → Z ∈ sameZs := by decide
theorem same_z_29 : sameCoverZ {0,2,3,4} := by decide
theorem same_z_45 : sameCoverZ {0,2,3,5} := by decide
theorem same_z_53 : sameCoverZ {0,2,4,5} := by decide
theorem same_z_57 : sameCoverZ {0,3,4,5} := by decide
theorem same_z_60 : sameCoverZ {2,3,4,5} := by decide
theorem same_z_77 : sameCoverZ {0,2,3,6} := by decide
theorem same_z_85 : sameCoverZ {0,2,4,6} := by decide
theorem same_z_89 : sameCoverZ {0,3,4,6} := by decide
theorem same_z_92 : sameCoverZ {2,3,4,6} := by decide
theorem same_z_101 : sameCoverZ {0,2,5,6} := by decide
theorem same_z_105 : sameCoverZ {0,3,5,6} := by decide
theorem same_z_108 : sameCoverZ {2,3,5,6} := by decide
theorem same_z_113 : sameCoverZ {0,4,5,6} := by decide
theorem same_z_116 : sameCoverZ {2,4,5,6} := by decide
theorem same_z_120 : sameCoverZ {3,4,5,6} := by decide
theorem same_z_checked (Z : Finset C) (h : Z ∈ sameZs) : sameCoverZ Z := by
  simp only [sameZs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact same_z_29
  · exact same_z_45
  · exact same_z_53
  · exact same_z_57
  · exact same_z_60
  · exact same_z_77
  · exact same_z_85
  · exact same_z_89
  · exact same_z_92
  · exact same_z_101
  · exact same_z_105
  · exact same_z_108
  · exact same_z_113
  · exact same_z_116
  · exact same_z_120
end Main7A2.NearOrbit
