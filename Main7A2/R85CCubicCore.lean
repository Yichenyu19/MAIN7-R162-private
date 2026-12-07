import Main7A2.R85CCubicFourteen
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def CubicCore (G : SimpleGraph V) [DecidableRel G.Adj] (v b : V) : Finset V :=
  insert v (insert b (FreeFull G))

theorem cubic_core_card (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {v b : V} (hv : G.degree v=3) (hb : G.degree b=5) :
    (CubicCore G v b).card=4 := by
  obtain ⟨_,_,hF,_⟩ := two_two_other_low_profile hc h2 hQ (v:=v) (by omega) (by omega)
  have hf (q : V) (hq : q∈FreeFull G) : G.degree q=6 :=
    (mem_degreeClass G q 6).1 (mem_sdiff.mp hq).1
  have hbn : b∉FreeFull G := by intro h; have := hf b h; omega
  have hvn : v∉insert b (FreeFull G) := by
    intro h
    rcases mem_insert.mp h with h | h
    · rw [h,hb] at hv
      omega
    · have := hf v h
      omega
  unfold CubicCore
  rw [card_insert_of_notMem hvn,card_insert_of_notMem hbn,hF]

theorem cubic_core_disjoint (hc : SixCritical G) {v b : V}
    (hv : G.degree v=3) (hb : G.degree b=5) :
    ∀ w∈CubicCore G v b, w∉degreeClass G 2 ∧ w∉TwoSupports G ∧ w∉CleanSix G := by
  intro w hw
  have hs (w : V) (hw : w∈TwoSupports G) : G.degree w=6 := by
    obtain ⟨a,ha,ea⟩ := two_support_mem.mp hw
    exact two_owner_full hc ha ea
  have hc' (w : V) (hw : w∈CleanSix G) : G.degree w=6 :=
    (mem_degreeClass G w 6).1 (mem_filter.mp hw).1
  rcases mem_insert.mp hw with h | h
  · subst w
    exact ⟨fun h => by have := (mem_degreeClass G v 2).1 h; omega,
      fun h => by have := hs v h; omega,fun h => by have := hc' v h; omega⟩
  · rcases mem_insert.mp h with h | h
    · subst w
      exact ⟨fun h => by have := (mem_degreeClass G b 2).1 h; omega,
        fun h => by have := hs b h; omega,fun h => by have := hc' b h; omega⟩
    · have hf := (mem_degreeClass G w 6).1 (mem_sdiff.mp h).1
      exact ⟨fun h => by have := (mem_degreeClass G w 2).1 h; omega,
        fun h' => (mem_sdiff.mp h).2 (mem_union_left _ h'),
        fun h' => (mem_sdiff.mp h).2 (mem_union_right _ h')⟩

theorem cubic_core_cover (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {v b : V} (hv : G.degree v=3) (hb : G.degree b=5) (e : G.Adj b v) :
    ∀ w, w∈degreeClass G 2 ∨ w∈TwoSupports G ∨ w∈CleanSix G ∨ w∈CubicCore G v b := by
  intro w
  have hm := min_degree_two hc w
  have hd := hc.degree_le_six w
  by_cases h : G.degree w=2
  · exact Or.inl ((mem_degreeClass G w 2).2 h)
  by_cases h' : G.degree w=6
  · have hw := (mem_degreeClass G w 6).2 h'
    rw [full_split hc] at hw
    rcases mem_union.mp hw with hw | hw
    · rcases mem_union.mp hw with hw | hw
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr (Or.inl hw))
    · exact Or.inr (Or.inr (Or.inr (mem_insert_of_mem (mem_insert_of_mem hw))))
  have hw : G.degree w=5 ∨ (3≤G.degree w ∧ G.degree w≤4) := by omega
  rcases hw with hw | hw
  · have h5 := (mem_degreeClass G w 5).2 hw
    rw [two_two_cubic_five_unique hc h2 hQ hv hb e] at h5
    exact Or.inr (Or.inr (Or.inr (mem_insert_of_mem (mem_insert.mpr (Or.inl (mem_singleton.mp h5))))))
  · have he := two_two_cubic_unique hc h2 hQ hv w hw.1 hw.2
    exact Or.inr (Or.inr (Or.inr (mem_insert.mpr (Or.inl he))))

theorem cubic_core_avoids_support (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {v b : V} (hv : G.degree v=3) (hb : G.degree b=5)
    {q w : V} (hq : q∈TwoSupports G) (hw : w∈CubicCore G v b) :
    ¬G.Adj q w := by
  intro e
  rcases mem_insert.mp hw with h | h
  · subst w
    obtain ⟨a,ha,ea⟩ := two_support_mem.mp hq
    have he := two_owner_private hc ha ea.symm e (by omega : G.degree v<6)
    rw [he,ha] at hv
    omega
  · rcases mem_insert.mp h with h | h
    · subst w
      exact five_avoids_two_support hc hb hq e.symm
    · obtain ⟨_,_,_,hrow⟩ := two_two_other_low_profile hc h2 hQ (v:=v) (by omega) (by omega)
      have hh := mem_filter.mp (hrow.symm ▸ h)
      exact two_support_avoids_cubic_full hc hv hq ((G.mem_neighborFinset v w).1 hh.1).symm hh.2 e

theorem cubic_clean_core_rows (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {v b : V} (hv : G.degree v=3) (hb : G.degree b=5) (e : G.Adj b v) :
    (∀ c∈CleanSix G, neighboursIn G (CubicCore G v b) c=2) ∧
    (∀ c∈CleanSix G, ∀ d∈CleanSix G, ¬G.Adj c d) := by
  classical
  obtain ⟨_,hc4,_,_⟩ := two_two_other_low_profile hc h2 hQ (v:=v) (by omega) (by omega)
  obtain ⟨_,_,hN⟩ := two_two_cubic_clean_saturation hc h2 hQ hv hb e
  let C := CleanSix G
  let S := TwoSupports G
  let D := CubicCore G v b
  have hs4 : S.card=4 := by change (TwoSupports G).card=4; rw [two_support_card hc,h2]
  have hsN (c : V) (hc' : c∈C) : S⊆G.neighborFinset c := by
    intro q hq
    obtain ⟨a,ha,ea⟩ := two_support_mem.mp hq
    have h := two_support_clean_row hc ha ea
    have he : C.filter (G.Adj q)=C := eq_of_subset_of_card_le (filter_subset _ _) (by
      change 4≤(C.filter (G.Adj q)).card at h
      change C.card=4 at hc4
      omega)
    exact (G.mem_neighborFinset c q).2 ((mem_filter.mp (he.symm ▸ hc')).2.symm)
  refine ⟨?_,?_⟩
  · intro c hc'
    have hdN : D.filter (G.Adj c)⊆G.neighborFinset c := fun w hw => (G.mem_neighborFinset c w).2 (mem_filter.mp hw).2
    have hd : Disjoint S (D.filter (G.Adj c)) := by
      apply disjoint_left.mpr
      intro w hw hD
      exact (cubic_core_disjoint hc hv hb w (mem_filter.mp hD).1).2.1 hw
    have hEq : S∪D.filter (G.Adj c)=G.neighborFinset c := by
      apply Subset.antisymm
      · exact union_subset (hsN c hc') hdN
      · intro w hw
        rcases mem_union.mp (hN c hc' hw) with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_insert_of_mem h,(G.mem_neighborFinset c w).1 hw⟩)
    have hh := congrArg Finset.card hEq
    rw [card_union_of_disjoint hd,hs4,SimpleGraph.card_neighborFinset_eq_degree] at hh
    have hc6 := (mem_degreeClass G c 6).1 (mem_filter.mp hc').1
    rw [r35c_neighboursIn_card]
    change 4+(D.filter (G.Adj c)).card=G.degree c at hh
    change ((D.filter (G.Adj c)).card:ℤ)=2
    omega
  · intro c hc' d hd e'
    have hh := hN c hc' ((G.mem_neighborFinset c d).2 e')
    rcases mem_union.mp hh with hh | hh
    · exact disjoint_left.mp (two_support_clean_disjoint hc) hh hd
    · exact (cubic_core_disjoint hc hv hb d (mem_insert_of_mem hh)).2.2 hd

end Main7A2.SixDensityLocal
#print axioms Main7A2.SixDensityLocal.cubic_core_card
#print axioms Main7A2.SixDensityLocal.cubic_core_disjoint
#print axioms Main7A2.SixDensityLocal.cubic_core_cover
#print axioms Main7A2.SixDensityLocal.cubic_core_avoids_support
#print axioms Main7A2.SixDensityLocal.cubic_clean_core_rows
