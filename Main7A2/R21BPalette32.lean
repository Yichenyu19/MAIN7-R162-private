import Main7A2.NearOrbitPaletteCover
import Main7A2.NearOrbitCertData32
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def r21bPal32Zs : List (Finset C) := [{0,2,3,4},{0,2,3,5},{0,2,4,5},{0,3,4,5},{2,3,4,5},{0,2,3,6},{0,2,4,6},{0,3,4,6},{2,3,4,6},{0,2,5,6},{0,3,5,6},{2,3,5,6},{0,4,5,6},{2,4,5,6},{3,4,5,6}]
def r21bPal32Ts : List (Finset C) := [{0,1,2,3,4},{0,1,2,3,5},{0,1,2,4,5},{0,1,3,4,5},{0,2,3,4,5},{1,2,3,4,5},{0,1,2,3,6},{0,1,2,4,6},{0,1,3,4,6},{0,2,3,4,6},{1,2,3,4,6},{0,1,2,5,6},{0,1,3,5,6},{0,2,3,5,6},{1,2,3,5,6},{0,1,4,5,6},{0,2,4,5,6},{1,2,4,5,6},{0,3,4,5,6},{1,3,4,5,6},{2,3,4,5,6}]
def r21bPal32Pairs : List PalettePair := [({0,2,5,6},{0,1,2,5,6}),
({0,2,5,6},{0,1,2,4,6}),
({0,2,5,6},{0,1,4,5,6}),
({0,2,5,6},{0,2,4,5,6}),
({0,2,5,6},{1,2,4,5,6}),
({0,2,5,6},{0,1,2,3,4}),
({0,2,5,6},{0,1,3,4,6}),
({0,2,5,6},{0,2,3,4,6}),
({0,2,5,6},{1,2,3,4,6}),
({0,2,5,6},{0,3,4,5,6}),
({0,2,5,6},{1,3,4,5,6}),
({0,2,5,6},{2,3,4,5,6}),
({0,4,5,6},{0,1,2,5,6}),
({0,4,5,6},{0,1,4,5,6}),
({0,4,5,6},{0,2,4,5,6}),
({0,4,5,6},{1,2,4,5,6}),
({0,4,5,6},{0,1,2,3,6}),
({0,4,5,6},{0,1,3,5,6}),
({0,4,5,6},{0,2,3,5,6}),
({0,4,5,6},{1,2,3,5,6}),
({0,4,5,6},{0,3,4,5,6}),
({0,4,5,6},{1,3,4,5,6}),
({0,4,5,6},{2,3,4,5,6}),
({2,4,5,6},{0,1,2,5,6}),
({2,4,5,6},{0,1,4,5,6}),
({2,4,5,6},{0,2,4,5,6}),
({2,4,5,6},{1,2,4,5,6}),
({2,4,5,6},{0,1,2,3,6}),
({2,4,5,6},{0,1,3,5,6}),
({2,4,5,6},{0,2,3,5,6}),
({2,4,5,6},{1,2,3,5,6}),
({2,4,5,6},{0,3,4,5,6}),
({2,4,5,6},{1,3,4,5,6}),
({2,4,5,6},{2,3,4,5,6}),
({3,4,5,6},{0,1,2,5,6}),
({3,4,5,6},{0,1,4,5,6}),
({3,4,5,6},{0,2,4,5,6}),
({3,4,5,6},{1,2,4,5,6}),
({3,4,5,6},{0,3,4,5,6}),
({3,4,5,6},{1,3,4,5,6}),
({3,4,5,6},{2,3,4,5,6})]

theorem r21b_pal32_Z_complete : ∀ Z ∈ (univ : Finset C).powerset, Z.card = 4 → (1 : C) ∉ Z → Z ∈ r21bPal32Zs := by decide
theorem r21b_pal32_T_complete : ∀ T ∈ (univ : Finset C).powerset, T.card = 5 → T ∈ r21bPal32Ts := by decide
theorem r21b_pal32_z_29 : ∀ T ∈ r21bPal32Ts, paletteCovered r21bPal32Pairs {0,2,3,4} T := by decide
theorem r21b_pal32_z_45 : ∀ T ∈ r21bPal32Ts, paletteCovered r21bPal32Pairs {0,2,3,5} T := by decide
theorem r21b_pal32_z_53 : ∀ T ∈ r21bPal32Ts, paletteCovered r21bPal32Pairs {0,2,4,5} T := by decide
theorem r21b_pal32_z_57 : ∀ T ∈ r21bPal32Ts, paletteCovered r21bPal32Pairs {0,3,4,5} T := by decide
theorem r21b_pal32_z_60 : ∀ T ∈ r21bPal32Ts, paletteCovered r21bPal32Pairs {2,3,4,5} T := by decide
theorem r21b_pal32_z_77 : ∀ T ∈ r21bPal32Ts, paletteCovered r21bPal32Pairs {0,2,3,6} T := by decide
theorem r21b_pal32_z_85 : ∀ T ∈ r21bPal32Ts, paletteCovered r21bPal32Pairs {0,2,4,6} T := by decide
theorem r21b_pal32_z_89 : ∀ T ∈ r21bPal32Ts, paletteCovered r21bPal32Pairs {0,3,4,6} T := by decide
theorem r21b_pal32_z_92 : ∀ T ∈ r21bPal32Ts, paletteCovered r21bPal32Pairs {2,3,4,6} T := by decide
theorem r21b_pal32_z_101 : ∀ T ∈ r21bPal32Ts, paletteCovered r21bPal32Pairs {0,2,5,6} T := by decide
theorem r21b_pal32_z_105 : ∀ T ∈ r21bPal32Ts, paletteCovered r21bPal32Pairs {0,3,5,6} T := by decide
theorem r21b_pal32_z_108 : ∀ T ∈ r21bPal32Ts, paletteCovered r21bPal32Pairs {2,3,5,6} T := by decide
theorem r21b_pal32_z_113 : ∀ T ∈ r21bPal32Ts, paletteCovered r21bPal32Pairs {0,4,5,6} T := by decide
theorem r21b_pal32_z_116 : ∀ T ∈ r21bPal32Ts, paletteCovered r21bPal32Pairs {2,4,5,6} T := by decide
theorem r21b_pal32_z_120 : ∀ T ∈ r21bPal32Ts, paletteCovered r21bPal32Pairs {3,4,5,6} T := by decide

theorem r21b_pal32_covered (Z T : Finset C) (hz : Z.card + 3 = 7) (ht : T.card + 2 = 7) (hm : (1 : C) ∉ Z) (_ : false = true → Z = T) : paletteCovered r21bPal32Pairs Z T := by
  have hZ := r21b_pal32_Z_complete Z (by simp) (by omega) hm
  have hT := r21b_pal32_T_complete T (by simp) (by omega)
  simp only [r21bPal32Zs,List.mem_cons,List.not_mem_nil,or_false] at hZ
  rcases hZ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r21b_pal32_z_29 T hT
  · exact r21b_pal32_z_45 T hT
  · exact r21b_pal32_z_53 T hT
  · exact r21b_pal32_z_57 T hT
  · exact r21b_pal32_z_60 T hT
  · exact r21b_pal32_z_77 T hT
  · exact r21b_pal32_z_85 T hT
  · exact r21b_pal32_z_89 T hT
  · exact r21b_pal32_z_92 T hT
  · exact r21b_pal32_z_101 T hT
  · exact r21b_pal32_z_105 T hT
  · exact r21b_pal32_z_108 T hT
  · exact r21b_pal32_z_113 T hT
  · exact r21b_pal32_z_116 T hT
  · exact r21b_pal32_z_120 T hT
end Main7A2.NearOrbit
#print axioms Main7A2.NearOrbit.r21b_pal32_covered
