import Main7A2.NearOrbitPaletteCover
import Main7A2.NearOrbitCertData43
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def r22cPal43Zs : List (Finset C) := [{0,2,3},{0,2,4},{0,3,4},{2,3,4},{0,2,5},{0,3,5},{2,3,5},{0,4,5},{2,4,5},{3,4,5},{0,2,6},{0,3,6},{2,3,6},{0,4,6},{2,4,6},{3,4,6},{0,5,6},{2,5,6},{3,5,6},{4,5,6}]
def r22cPal43Ts : List (Finset C) := [{0,1,2,3},{0,1,2,4},{0,1,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,5},{0,1,3,5},{0,2,3,5},{1,2,3,5},{0,1,4,5},{0,2,4,5},{1,2,4,5},{0,3,4,5},{1,3,4,5},{2,3,4,5},{0,1,2,6},{0,1,3,6},{0,2,3,6},{1,2,3,6},{0,1,4,6},{0,2,4,6},{1,2,4,6},{0,3,4,6},{1,3,4,6},{2,3,4,6},{0,1,5,6},{0,2,5,6},{1,2,5,6},{0,3,5,6},{1,3,5,6},{2,3,5,6},{0,4,5,6},{1,4,5,6},{2,4,5,6},{3,4,5,6}]
def r22cPal43Pairs : List PalettePair := [({0,2,6},{0,1,2,6}),
({0,2,6},{0,1,2,5}),
({0,2,6},{0,1,5,6}),
({0,2,6},{0,2,5,6}),
({0,2,6},{1,2,5,6}),
({0,2,6},{0,1,4,5}),
({0,2,6},{0,2,4,5}),
({0,2,6},{1,2,4,5}),
({0,2,6},{0,4,5,6}),
({0,2,6},{1,4,5,6}),
({0,2,6},{2,4,5,6}),
({0,2,6},{0,3,4,5}),
({0,2,6},{1,3,4,5}),
({0,2,6},{2,3,4,5}),
({0,2,6},{3,4,5,6}),
({0,5,6},{0,1,2,6}),
({0,5,6},{0,1,5,6}),
({0,5,6},{0,2,5,6}),
({0,5,6},{1,2,5,6}),
({0,5,6},{0,1,2,4}),
({0,5,6},{0,1,4,6}),
({0,5,6},{0,2,4,6}),
({0,5,6},{1,2,4,6}),
({0,5,6},{0,4,5,6}),
({0,5,6},{1,4,5,6}),
({0,5,6},{2,4,5,6}),
({0,5,6},{0,1,3,4}),
({0,5,6},{0,2,3,4}),
({0,5,6},{1,2,3,4}),
({0,5,6},{0,3,4,6}),
({0,5,6},{1,3,4,6}),
({0,5,6},{2,3,4,6}),
({0,5,6},{3,4,5,6}),
({2,5,6},{0,1,2,6}),
({2,5,6},{0,1,5,6}),
({2,5,6},{0,2,5,6}),
({2,5,6},{1,2,5,6}),
({2,5,6},{0,1,2,4}),
({2,5,6},{0,1,4,6}),
({2,5,6},{0,2,4,6}),
({2,5,6},{1,2,4,6}),
({2,5,6},{0,4,5,6}),
({2,5,6},{1,4,5,6}),
({2,5,6},{2,4,5,6}),
({2,5,6},{0,1,3,4}),
({2,5,6},{0,2,3,4}),
({2,5,6},{1,2,3,4}),
({2,5,6},{0,3,4,6}),
({2,5,6},{1,3,4,6}),
({2,5,6},{2,3,4,6}),
({2,5,6},{3,4,5,6}),
({4,5,6},{0,1,2,6}),
({4,5,6},{0,1,5,6}),
({4,5,6},{0,2,5,6}),
({4,5,6},{1,2,5,6}),
({4,5,6},{0,4,5,6}),
({4,5,6},{1,4,5,6}),
({4,5,6},{2,4,5,6}),
({4,5,6},{0,1,2,3}),
({4,5,6},{0,1,3,6}),
({4,5,6},{0,2,3,6}),
({4,5,6},{1,2,3,6}),
({4,5,6},{0,3,5,6}),
({4,5,6},{1,3,5,6}),
({4,5,6},{2,3,5,6}),
({4,5,6},{3,4,5,6})]

theorem r22c_pal43_Z_complete : ∀ Z ∈ (univ : Finset C).powerset, Z.card = 3 → (1 : C) ∉ Z → Z ∈ r22cPal43Zs := by decide
theorem r22c_pal43_T_complete : ∀ T ∈ (univ : Finset C).powerset, T.card = 4 → T ∈ r22cPal43Ts := by decide
theorem r22c_pal43_z_13 : ∀ T ∈ r22cPal43Ts, paletteCovered r22cPal43Pairs {0,2,3} T := by decide
theorem r22c_pal43_z_21 : ∀ T ∈ r22cPal43Ts, paletteCovered r22cPal43Pairs {0,2,4} T := by decide
theorem r22c_pal43_z_25 : ∀ T ∈ r22cPal43Ts, paletteCovered r22cPal43Pairs {0,3,4} T := by decide
theorem r22c_pal43_z_28 : ∀ T ∈ r22cPal43Ts, paletteCovered r22cPal43Pairs {2,3,4} T := by decide
theorem r22c_pal43_z_37 : ∀ T ∈ r22cPal43Ts, paletteCovered r22cPal43Pairs {0,2,5} T := by decide
theorem r22c_pal43_z_41 : ∀ T ∈ r22cPal43Ts, paletteCovered r22cPal43Pairs {0,3,5} T := by decide
theorem r22c_pal43_z_44 : ∀ T ∈ r22cPal43Ts, paletteCovered r22cPal43Pairs {2,3,5} T := by decide
theorem r22c_pal43_z_49 : ∀ T ∈ r22cPal43Ts, paletteCovered r22cPal43Pairs {0,4,5} T := by decide
theorem r22c_pal43_z_52 : ∀ T ∈ r22cPal43Ts, paletteCovered r22cPal43Pairs {2,4,5} T := by decide
theorem r22c_pal43_z_56 : ∀ T ∈ r22cPal43Ts, paletteCovered r22cPal43Pairs {3,4,5} T := by decide
theorem r22c_pal43_z_69 : ∀ T ∈ r22cPal43Ts, paletteCovered r22cPal43Pairs {0,2,6} T := by decide
theorem r22c_pal43_z_73 : ∀ T ∈ r22cPal43Ts, paletteCovered r22cPal43Pairs {0,3,6} T := by decide
theorem r22c_pal43_z_76 : ∀ T ∈ r22cPal43Ts, paletteCovered r22cPal43Pairs {2,3,6} T := by decide
theorem r22c_pal43_z_81 : ∀ T ∈ r22cPal43Ts, paletteCovered r22cPal43Pairs {0,4,6} T := by decide
theorem r22c_pal43_z_84 : ∀ T ∈ r22cPal43Ts, paletteCovered r22cPal43Pairs {2,4,6} T := by decide
theorem r22c_pal43_z_88 : ∀ T ∈ r22cPal43Ts, paletteCovered r22cPal43Pairs {3,4,6} T := by decide
theorem r22c_pal43_z_97 : ∀ T ∈ r22cPal43Ts, paletteCovered r22cPal43Pairs {0,5,6} T := by decide
theorem r22c_pal43_z_100 : ∀ T ∈ r22cPal43Ts, paletteCovered r22cPal43Pairs {2,5,6} T := by decide
theorem r22c_pal43_z_104 : ∀ T ∈ r22cPal43Ts, paletteCovered r22cPal43Pairs {3,5,6} T := by decide
theorem r22c_pal43_z_112 : ∀ T ∈ r22cPal43Ts, paletteCovered r22cPal43Pairs {4,5,6} T := by decide

theorem r22c_pal43_covered (Z T : Finset C) (hz : Z.card + 4 = 7) (ht : T.card + 3 = 7) (hm : (1 : C) ∉ Z) (_ : false = true → Z = T) : paletteCovered r22cPal43Pairs Z T := by
  have hZ := r22c_pal43_Z_complete Z (by simp) (by omega) hm
  have hT := r22c_pal43_T_complete T (by simp) (by omega)
  simp only [r22cPal43Zs,List.mem_cons,List.not_mem_nil,or_false] at hZ
  rcases hZ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r22c_pal43_z_13 T hT
  · exact r22c_pal43_z_21 T hT
  · exact r22c_pal43_z_25 T hT
  · exact r22c_pal43_z_28 T hT
  · exact r22c_pal43_z_37 T hT
  · exact r22c_pal43_z_41 T hT
  · exact r22c_pal43_z_44 T hT
  · exact r22c_pal43_z_49 T hT
  · exact r22c_pal43_z_52 T hT
  · exact r22c_pal43_z_56 T hT
  · exact r22c_pal43_z_69 T hT
  · exact r22c_pal43_z_73 T hT
  · exact r22c_pal43_z_76 T hT
  · exact r22c_pal43_z_81 T hT
  · exact r22c_pal43_z_84 T hT
  · exact r22c_pal43_z_88 T hT
  · exact r22c_pal43_z_97 T hT
  · exact r22c_pal43_z_100 T hT
  · exact r22c_pal43_z_104 T hT
  · exact r22c_pal43_z_112 T hT
end Main7A2.NearOrbit
#print axioms Main7A2.NearOrbit.r22c_pal43_covered
