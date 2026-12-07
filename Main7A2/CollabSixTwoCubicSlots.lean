import Main7A2.CollabSixTwoCubic
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem active_six_has_low {q : V} (hq : q ∈ activeSix G) :
    ∃ a, G.Adj q a ∧ G.degree a ≤ 4 := by
  classical
  obtain ⟨hq6,hqnot⟩ := mem_sdiff.mp hq
  have hn : q ∉ CleanSix G := fun h => hqnot (mem_union_right _ h)
  have hd : q ∈ degreeClass G 6 := (mem_degreeClass G q 6).2 (mem_filter.mp hq6).2
  have h : ¬ ∀ a, G.Adj q a → 5 ≤ G.degree a := fun h => hn (mem_filter.mpr ⟨hd,h⟩)
  push Not at h
  obtain ⟨a,e,ha⟩ := h
  exact ⟨a,e,by omega⟩

/-- No active full support can meet a private degree-two support. -/
theorem active_two_nonadj (hc : SixCritical G) {q p : V}
    (hq : q ∈ activeSix G) (hp : p ∈ TwoSupports G) : ¬ G.Adj p q := by
  intro e
  obtain ⟨a,ha,ea⟩ := two_support_mem.mp hp
  obtain ⟨b,eb,hb⟩ := active_six_has_low hq
  have hq6 := (mem_filter.mp (mem_sdiff.mp hq).1).2
  have hp6 := two_owner_full hc ha ea
  have haq : a≠q := by intro h; rw [h,hq6] at ha; omega
  have hab : a≠b := by
    intro h
    subst b
    exact (mem_sdiff.mp hq).2 (mem_union_left _ (two_support_mem.mpr ⟨a,ha,eb.symm⟩))
  have hpb : p≠b := by intro h; rw [← h,hp6] at hb; omega
  have h := two_remote_degree hc ha ea e eb haq hab hpb
  omega

theorem two_cubic_population (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {a : V} (ha : G.degree a=3) :
    (TwoSupports G).card=4 ∧ (CleanSix G).card=4 ∧ (activeSix G).card=2 := by
  have hp := SixDensityLocal.two_support_card hc
  have hR := (two_owners_cubic_row hc h2 hQ ha).1
  have hC := two_clean_four hc (by omega)
  have h := active_six_card hc
  omega

theorem two_cubic_clean_row (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {a : V} (ha : G.degree a=3) {c : V} (hcC : c∈CleanSix G) :
    neighboursIn G (TwoSupports G) c=4 := by
  classical
  obtain ⟨hP,hC,_⟩ := two_cubic_population hc h2 hQ ha
  have h : (TwoSupports G).filter (G.Adj c)=TwoSupports G := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    apply card_le_card
    intro p hp
    obtain ⟨b,hb,eb⟩ := two_support_mem.mp hp
    have hh := two_support_clean_row hc hb eb
    have he : (CleanSix G).filter (G.Adj p)=CleanSix G :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    exact mem_filter.mpr ⟨hp,((mem_filter.mp (he.symm ▸ hcC)).2).symm⟩
  rw [r35c_neighboursIn_card,h,hP]
  norm_num

/-- The full class is exactly the disjoint union of the three populations. -/
theorem six_population_union (hc : SixCritical G) :
    degreeVertices G 6 = (TwoSupports G ∪ CleanSix G) ∪ activeSix G := by
  classical
  ext q
  constructor
  · intro hq
    by_cases h : q∈TwoSupports G ∪ CleanSix G
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hq,h⟩)
  · intro hq
    rcases mem_union.mp hq with h | h
    · rcases mem_union.mp h with h | h
      · obtain ⟨b,hb,e⟩ := two_support_mem.mp h
        exact mem_filter.mpr ⟨mem_univ _,two_owner_full hc hb e⟩
      · exact mem_filter.mpr ⟨mem_univ _,(mem_degreeClass G q 6).1 (mem_filter.mp h).1⟩
    · exact (mem_sdiff.mp h).1

theorem active_two_zero (hc : SixCritical G) {q : V} (hq : q∈activeSix G) :
    neighboursIn G (TwoSupports G) q=0 := by
  rw [r35c_neighboursIn_card]
  have he : (TwoSupports G).filter (G.Adj q)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact active_two_nonadj hc hq (mem_filter.mp hp).1 (mem_filter.mp hp).2.symm
  rw [he,card_empty]
  norm_num

theorem two_cubic_active_clean (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {a q : V} (ha : G.degree a=3) (hq : q∈activeSix G) :
    3≤neighboursIn G (CleanSix G) q := by
  classical
  obtain ⟨hR,hrow,_,_,_⟩ := two_owners_cubic_row hc h2 hQ ha
  have hqa := (G.mem_neighborFinset a q).mp (mem_filter.mp (hrow.symm ▸ hq)).1
  have hv := six_full_row_of_low hc hqa.symm (by omega)
  have hdis : Disjoint (TwoSupports G ∪ CleanSix G) (activeSix G) := by
    apply disjoint_left.mpr
    intro v hv hv'
    exact (mem_sdiff.mp hv').2 hv
  rw [six_population_union hc,neighboursIn_disjoint_union G hdis,
    neighboursIn_disjoint_union G (two_support_clean_disjoint hc),active_two_zero hc hq,zero_add] at hv
  have he : (activeSix G).filter (G.Adj q) ⊆ (activeSix G).erase q := by
    intro v hv
    exact mem_erase.mpr ⟨(mem_filter.mp hv).2.ne.symm,(mem_filter.mp hv).1⟩
  have hh := card_le_card he
  rw [card_erase_of_mem hq,hR] at hh
  simp only [r35c_neighboursIn_card] at hv ⊢
  omega

end Main7A2.Collab
#print axioms Main7A2.Collab.active_six_has_low
#print axioms Main7A2.Collab.active_two_nonadj
#print axioms Main7A2.Collab.two_cubic_population
#print axioms Main7A2.Collab.two_cubic_clean_row
#print axioms Main7A2.Collab.six_population_union
#print axioms Main7A2.Collab.active_two_zero
#print axioms Main7A2.Collab.two_cubic_active_clean
