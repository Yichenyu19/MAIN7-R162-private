import Main7A2.CollabSixTwoCubicMiss
import Main7A2.R81CThirteenTable
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem two_cubic_cover (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {a b : V} (ha : G.degree a=3) (hW : degreeClass G 5={b}) (v : V) :
    G.degree v=2 ∨ v=a ∨ v=b ∨ v∈TwoSupports G ∨ v∈CleanSix G ∨ v∈activeSix G := by
  have hm := min_degree_two hc v
  have hcap := hc.degree_le_six v
  have hd : G.degree v=2 ∨ (3≤G.degree v ∧ G.degree v≤4) ∨ G.degree v=5 ∨ G.degree v=6 := by omega
  rcases hd with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (two_owners_cubic_unique hc h2 hQ ha h.1 h.2))
  · have hw := (mem_degreeClass G v 5).2 h
    rw [hW,mem_singleton] at hw
    exact Or.inr (Or.inr (Or.inl hw))
  · have hq : v∈degreeVertices G 6 := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [six_population_union hc] at hq
    rcases mem_union.mp hq with hq|hq
    · rcases mem_union.mp hq with hq|hq
      · exact Or.inr (Or.inr (Or.inr (Or.inl hq)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq))))

theorem two_cubic_owner_support_row (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {a b z p : V} (ha : G.degree a=3) (hb : G.degree b=5)
    (hW : degreeClass G 5={b}) (hz : G.degree z=2) (ez : G.Adj z p) :
    G.neighborFinset p ⊆ insert z (CleanSix G ∪ (G.neighborFinset z).erase p) := by
  intro w hw
  have e := (G.mem_neighborFinset p w).mp hw
  rcases two_cubic_cover hc h2 hQ ha hW w with h|h|h|h|h|h
  · exact mem_insert.mpr (Or.inl (two_owner_private hc hz ez.symm e (by omega)))
  · subst w
    have he := two_owner_private hc hz ez.symm e (by omega)
    rw [he,hz] at ha
    omega
  · subst w
    have he := two_owner_private hc hz ez.symm e (by omega)
    rw [he,hz] at hb
    omega
  · obtain ⟨z',hz',ez'⟩ := two_support_mem.mp h
    have he := two_support_edge_same_owner hc hz hz' ez ez' e
    subst z'
    exact mem_insert.mpr (Or.inr (mem_union_right _ (mem_erase.mpr ⟨e.ne.symm,
      (G.mem_neighborFinset z w).mpr ez'⟩)))
  · exact mem_insert.mpr (Or.inr (mem_union_left _ h))
  · exact (active_two_nonadj hc h (two_support_mem.mpr ⟨z,hz,ez⟩) e).elim

theorem two_cubic_active_row (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {a b q : V} (ha : G.degree a=3)
    (hW : degreeClass G 5={b}) (hq : q∈activeSix G) :
    G.neighborFinset q ⊆ insert a (insert b (CleanSix G ∪ (activeSix G).erase q)) := by
  intro w hw
  have e := (G.mem_neighborFinset q w).mp hw
  rcases two_cubic_cover hc h2 hQ ha hW w with h|h|h|h|h|h
  · have hp := two_support_mem.mpr ⟨w,h,e.symm⟩
    exact ((mem_sdiff.mp hq).2 (mem_union_left _ hp)).elim
  · exact mem_insert.mpr (Or.inl h)
  · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl h)))
  · exact (active_two_nonadj hc hq h e.symm).elim
  · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_union_left _ h))))
  · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
      (mem_union_right _ (mem_erase.mpr ⟨e.ne.symm,h⟩)))))

/-- A clean full row has no spare slots after its four private
support neighbours and its two saturated active/five neighbours. -/
theorem two_cubic_clean_exact (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {a b c : V} (ha : G.degree a=3) (hb : G.degree b=5)
    (hcC : c∈CleanSix G)
    (hrow : neighboursIn G (activeSix G) c+
      neighboursIn G ({b}:Finset V) c=2) :
    G.neighborFinset c=TwoSupports G ∪
      ((activeSix G).filter (G.Adj c) ∪ ({b}:Finset V).filter (G.Adj c)) := by
  classical
  let P := TwoSupports G
  let R := (activeSix G).filter (G.Adj c)
  let B := ({b}:Finset V).filter (G.Adj c)
  have hP := (two_cubic_population hc h2 hQ ha).1
  have hp := two_cubic_clean_row hc h2 hQ ha hcC
  rw [r35c_neighboursIn_card] at hp
  have hpall : P.filter (G.Adj c)=P := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    change P.card≤(P.filter (G.Adj c)).card
    change P.card=4 at hP
    change ((P.filter (G.Adj c)).card:ℤ)=4 at hp
    omega
  have hsub : P ∪ (R∪B) ⊆ G.neighborFinset c := by
    intro w hw
    apply (G.mem_neighborFinset c w).mpr
    rcases mem_union.mp hw with h|h
    · exact (mem_filter.mp (hpall.symm ▸ h)).2
    · rcases mem_union.mp h with h|h
      · exact (mem_filter.mp h).2
      · exact (mem_filter.mp h).2
  have hRB : Disjoint R B := by
    apply disjoint_left.mpr
    intro w hw h
    have he := mem_singleton.mp (mem_filter.mp h).1
    subst w
    have := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hw).1).1).2
    omega
  have hPB : Disjoint P (R∪B) := by
    apply disjoint_left.mpr
    intro w hw h
    rcases mem_union.mp h with hr|hr
    · exact (mem_sdiff.mp (mem_filter.mp hr).1).2 (mem_union_left _ hw)
    · have he := mem_singleton.mp (mem_filter.mp hr).1
      subst w
      obtain ⟨z,hz,ez⟩ := two_support_mem.mp hw
      have := two_owner_full hc hz ez
      omega
  have hcard : (P ∪ (R∪B)).card=6 := by
    rw [card_union_of_disjoint hPB,card_union_of_disjoint hRB]
    simp only [r35c_neighboursIn_card] at hrow
    change (R.card:ℤ)+(B.card:ℤ)=2 at hrow
    change P.card=4 at hP
    omega
  exact (eq_of_subset_of_card_le hsub (by
    rw [hcard,G.card_neighborFinset_eq_degree]
    exact hc.degree_le_six c)).symm

theorem two_cubic_a_exact (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {a b : V} (ha : G.degree a=3) (hb : G.degree b=5)
    (eb : G.Adj a b) : G.neighborFinset a=insert b (activeSix G) := by
  classical
  obtain ⟨hR,hrow,_,_,_⟩ := two_owners_cubic_row hc h2 hQ ha
  have hnot : b∉activeSix G := by
    intro h
    have := (mem_filter.mp (mem_sdiff.mp h).1).2
    omega
  have hsub : insert b (activeSix G) ⊆ G.neighborFinset a := by
    intro w hw
    rcases mem_insert.mp hw with h|h
    · subst w
      exact (G.mem_neighborFinset a b).mpr eb
    · rw [← hrow] at h
      exact (mem_filter.mp h).1
  exact (eq_of_subset_of_card_le hsub (by
    rw [card_insert_of_notMem hnot,hR,G.card_neighborFinset_eq_degree,ha])).symm

theorem two_cubic_b_exact (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {a b c d : V} (ha : G.degree a=3) (hb : G.degree b=5)
    (eb : G.Adj a b) (hcd : c≠d)
    (hbc : (CleanSix G).filter (G.Adj b)={c,d})
    (hrows : ∀ q∈activeSix G,G.Adj q b) :
    G.neighborFinset b=insert a (activeSix G ∪ {c,d}) := by
  classical
  have hR := (two_cubic_population hc h2 hQ ha).2.2
  have hdis : Disjoint (activeSix G) ({c,d}:Finset V) := by
    apply disjoint_left.mpr
    intro q hq h
    have hh := (mem_filter.mp (hbc.symm ▸ h)).1
    exact (mem_sdiff.mp hq).2 (mem_union_right _ hh)
  have hnot : a∉activeSix G ∪ {c,d} := by
    intro h
    rcases mem_union.mp h with h|h
    · have := (mem_filter.mp (mem_sdiff.mp h).1).2
      omega
    · have hh := (mem_filter.mp (hbc.symm ▸ h)).1
      have := (mem_degreeClass G a 6).1 (mem_filter.mp hh).1
      omega
  have hsub : insert a (activeSix G ∪ {c,d}) ⊆ G.neighborFinset b := by
    intro w hw
    apply (G.mem_neighborFinset b w).mpr
    rcases mem_insert.mp hw with h|h
    · subst w
      exact eb.symm
    · rcases mem_union.mp h with h|h
      · exact (hrows w h).symm
      · exact (mem_filter.mp (hbc.symm ▸ h)).2
  exact (eq_of_subset_of_card_le hsub (by
    rw [card_insert_of_notMem hnot,card_union_of_disjoint hdis,hR,
      card_insert_of_notMem (by simpa using hcd),card_singleton,
      G.card_neighborFinset_eq_degree,hb])).symm

end Main7A2.Collab
#print axioms Main7A2.Collab.two_cubic_cover
#print axioms Main7A2.Collab.two_cubic_owner_support_row
#print axioms Main7A2.Collab.two_cubic_active_row
#print axioms Main7A2.Collab.two_cubic_clean_exact
#print axioms Main7A2.Collab.two_cubic_a_exact
#print axioms Main7A2.Collab.two_cubic_b_exact
