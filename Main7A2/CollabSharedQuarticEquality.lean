import Main7A2.CollabSharedQuarticCapacity
open Main7 Finset Main7A2.AuditParity Main7A2.AuditSpecial.MarkedBudget
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- VAL bounds the number of six-neighbours without the sharp triangle lemma. -/
theorem collab_shared_quartic_six_cap (hc : SevenCritical G)
    {x t : V} (dx : G.degree x = 4) (ht : t ∈ fullNeighbours G x)
    (hl : (lowHits G t).card = 2) :
    4 ≤ (fullNeighbours G t).card ∧ neighboursIn G (degreeClass G 6) t ≤ 1 := by
  classical
  obtain ⟨e,dt⟩ := (mem_fullNeighbours G x t).1 ht
  let F := (G.neighborFinset t).filter (fun z => G.degree z = 7 ∧ z ≠ x)
  have hv : 8 ≤ G.degree x + F.card := hc.vizing_adjacency e.symm
  have hsub : F ⊆ fullNeighbours G t := by
    intro v hv
    obtain ⟨hn,hd,_⟩ := mem_filter.mp hv
    exact (mem_fullNeighbours G t v).2 ⟨(G.mem_neighborFinset t v).1 hn,hd⟩
  have hle := card_le_card hsub
  have h4 := four_class_degree hc t
  have h5 := lowHits_split (G := G) t
  rw [dt] at h4
  rw [hl] at h5
  have he : (degreeClass G 7).filter (G.Adj t) = fullNeighbours G t := by
    ext v
    simp [mem_fullNeighbours,mem_degreeClass,and_comm]
  rw [r35c_neighboursIn_card (G := G) (degreeClass G 7) t,he] at h4
  omega

/-- The entire equality geometry in the manuscript follows from
the explicit sharp local incidence hypotheses. -/
theorem collab_shared_quartic_equality (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y t : V} (dx : G.degree x = 4) (dy : G.degree y = 4)
    (ht : t ∈ fullNeighbours G x ∩ fullNeighbours G y)
    (hl : (lowHits G t).card = 2)
    (hx : (fullNeighbours G t ∩ fullNeighbours G x).card ≤ 1)
    (hy : (fullNeighbours G t ∩ fullNeighbours G y).card ≤ 1)
    (hbudget : (degreeClass G 7).card + (fullNeighbours G x ∩ fullNeighbours G y).card ≤ 10) :
    let A := fullNeighbours G t
    let X := fullNeighbours G x
    let Y := fullNeighbours G y
    let Q := degreeClass G 7
    Q.card + (X ∩ Y).card = 10 ∧
    neighboursIn G (degreeClass G 6) t = 1 ∧
    (A ∩ X).card = 1 ∧ (A ∩ Y).card = 1 ∧
    A ∩ X ∩ Y = ∅ ∧
    (Q \ (X ∪ Y)).card = 2 ∧
    Q \ (X ∪ Y) ⊆ A := by
  classical
  dsimp only
  let A := fullNeighbours G t
  let X := fullNeighbours G x
  let Y := fullNeighbours G y
  let Q := degreeClass G 7
  have hs := collab_shared_quartic_six_cap hc dx (mem_inter.mp ht).1 hl
  have hcap := collab_quartic_union_capacity hc hS dx dy ht hl
  dsimp only at hcap
  change 13 + ((A ∩ X ∩ Y).card : ℤ) ≤ (Q.card : ℤ) + ((X ∩ Y).card : ℤ) + neighboursIn G (degreeClass G 6) t + ((A ∩ X).card : ℤ) + ((A ∩ Y).card : ℤ) at hcap
  change (A ∩ X).card ≤ 1 at hx
  change (A ∩ Y).card ≤ 1 at hy
  change Q.card + (X ∩ Y).card ≤ 10 at hbudget
  change 4 ≤ A.card ∧ neighboursIn G (degreeClass G 6) t ≤ 1 at hs
  have hq : Q.card + (X ∩ Y).card = 10 := by omega
  have h6 : neighboursIn G (degreeClass G 6) t = 1 := by omega
  have hax : (A ∩ X).card = 1 := by omega
  have hay : (A ∩ Y).card = 1 := by omega
  have h0 : (A ∩ X ∩ Y).card = 0 := by omega
  have hdis : A ∩ X ∩ Y = ∅ := card_eq_zero.mp h0
  have hX : X.card = 4 := r94_quartic_full_card hc hS dx
  have hY : Y.card = 4 := r94_quartic_full_card hc hS dy
  have hQ (v : V) : fullNeighbours G v ⊆ Q := by
    intro w hw
    exact (mem_degreeClass G w 7).2 ((mem_fullNeighbours G v w).1 hw).2
  have hsub : X ∪ Y ⊆ Q := union_subset (hQ x) (hQ y)
  have hU := card_union_add_card_inter X Y
  have hOut : (Q \ (X ∪ Y)).card = 2 := by
    rw [card_sdiff_of_subset hsub]
    omega
  let L := (A ∩ X) ∪ (A ∩ Y) ∪ (Q \ (X ∪ Y))
  have hcover : A ⊆ L := by
    intro v hv
    by_cases hx' : v ∈ X
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hv,hx'⟩))
    by_cases hy' : v ∈ Y
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hv,hy'⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨hQ t hv,by simp [hx',hy']⟩)
  have hL : L.card ≤ A.card := by
    have h1 := card_union_le (A ∩ X) (A ∩ Y)
    have h2 := card_union_le ((A ∩ X) ∪ (A ∩ Y)) (Q \ (X ∪ Y))
    change L.card ≤ A.card
    change L.card ≤ _ at h2
    omega
  have he := eq_of_subset_of_card_le hcover hL
  refine ⟨hq,h6,hax,hay,hdis,hOut,?_⟩
  intro v hv
  change v ∈ A
  rw [he]
  exact mem_union_right _ hv

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.collab_shared_quartic_six_cap
#print axioms Main7A2.AuditSpecial.collab_shared_quartic_equality
