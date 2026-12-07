import Main7A2.R38CThreeCleanPrivateFourGate
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- Exact quartic charge signatures in the three-clean region,
including vertices which do not own a private support. -/
theorem r38c_three_clean_quartic_signatures (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hC : (clmzC G).Nonempty) (hz : (ActualClean G).card = 3)
    {v : V} (hv : G.degree v = 4) :
    let f := (fullNeighbours G v).card
    let p := (PrivateFourSlots G v).card
    let h := (HalfFourSlots G v).card
    (f = 2 ∧ p = 2 ∧ h = 0) ∨
    (f = 4 ∧ p = 0 ∧ h = 4) ∨
    (f = 4 ∧ p = 1 ∧ h = 0) := by
  classical
  dsimp only
  obtain ⟨hk,hp,_⟩ := r38c_three_clean_parameters G hc hS hC hz
  have hn5 (w : V) (e : G.Adj v w) : G.degree w ≠ 5 := by
    intro hw
    have h := C5_equality_weighted_structure_closed hc (r34c_all_C5 hc hS)
      (r34c_parent_empty G hc hS) (r34c_B_empty_of_C G hc hS hC) hS hz hk hp hw
    exact h.1 v e.symm hv
  have hzero := r38c_three_clean_quartic_zero G hc hS hC hz hv
  have he := four_weighted_capacity_identity hc hv hn5
  have heq : (2*(fullNeighbours G v).card + 4*(PrivateFourSlots G v).card +
      (HalfFourSlots G v).card : ℕ) = 12 := by
    have hq : 2*((fullNeighbours G v).card:ℚ) + 4*((PrivateFourSlots G v).card:ℚ) +
      ((HalfFourSlots G v).card:ℚ) = 12 := by linarith
    exact_mod_cast hq
  let F := fullNeighbours G v
  let P := PrivateFourSlots G v
  let H := HalfFourSlots G v
  have hPH : Disjoint P H := by
    apply disjoint_left.mpr
    intro w hw hh
    have h1 := (mem_filter.mp hw).2
    have h2 := (mem_filter.mp hh).2
    omega
  have hsub : P ∪ H ⊆ F := union_subset (filter_subset _ _) (filter_subset _ _)
  have hsum := card_le_card hsub
  rw [card_union_of_disjoint hPH] at hsum
  have hFN : F ⊆ G.neighborFinset v := by
    intro w hw
    exact (G.mem_neighborFinset v w).2 ((mem_fullNeighbours G v w).1 hw).1
  have hfmax := card_le_card hFN
  rw [SimpleGraph.card_neighborFinset_eq_degree,hv] at hfmax
  have hex (w : V) (hw : G.Adj v w) : G.degree w = 6 ∨ G.degree w = 7 := by
    have hsum := critical_adj_degree_sum G hc hw
    have hmax := hc.max_degree_le w
    have hn := hn5 w hw
    omega
  have hfmin : 2 ≤ F.card := by
    by_cases hf : F.card = 4
    · omega
    obtain ⟨w,hw,hn⟩ := exists_mem_notMem_of_card_lt_card (show F.card < (G.neighborFinset v).card by
      rw [SimpleGraph.card_neighborFinset_eq_degree,hv]; omega)
    have ev := (G.mem_neighborFinset v w).1 hw
    have hw6 := (hex w ev).resolve_right (fun h => hn ((mem_fullNeighbours G v w).2 ⟨ev,h⟩))
    exact FourSixRoot.full_count_ge_two (show FourSixRoot G w v from ⟨ev.symm,hw6,hv⟩) hc
  have hf3 : F.card ≠ 3 := by
    intro hf
    obtain ⟨w,hw,hn⟩ := exists_mem_notMem_of_card_lt_card (show F.card < (G.neighborFinset v).card by
      rw [SimpleGraph.card_neighborFinset_eq_degree,hv]; omega)
    have ev := (G.mem_neighborFinset v w).1 hw
    have hw6 := (hex w ev).resolve_right (fun h => hn ((mem_fullNeighbours G v w).2 ⟨ev,h⟩))
    obtain ⟨S,hSsub,hpriv,hcnt⟩ := four_six_at_least_two_private hc
      (show FourSixRoot G w v from ⟨ev.symm,hw6,hv⟩) (by change 3 ≤ F.card; omega)
    have hs : S ⊆ P := by
      intro u hu
      exact mem_filter.mpr ⟨hSsub hu,by rw [hpriv u hu,card_singleton]⟩
    have hh := card_le_card hs
    change 2*F.card + 4*P.card + H.card = 12 at heq
    omega
  change 2*F.card + 4*P.card + H.card = 12 at heq
  change (F.card = 2 ∧ P.card = 2 ∧ H.card = 0) ∨
    (F.card = 4 ∧ P.card = 0 ∧ H.card = 4) ∨
    (F.card = 4 ∧ P.card = 1 ∧ H.card = 0)
  omega

/-- A private quartic obstruction has exactly two candidate
signatures: two private full supports and two six-neighbours,
or four full neighbours of which exactly one is private. -/
theorem r38c_three_clean_private_four_signatures (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hC : (clmzC G).Nonempty) (hz : (ActualClean G).card = 3) :
    ∃ v, G.degree v = 4 ∧
      (((fullNeighbours G v).card = 2 ∧ (PrivateFourSlots G v).card = 2) ∨
       ((fullNeighbours G v).card = 4 ∧ (PrivateFourSlots G v).card = 1 ∧
        (HalfFourSlots G v).card = 0)) := by
  classical
  obtain ⟨w,v,hw,hv,hL⟩ := r38c_three_clean_requires_private_four G hc hS hC hz
  have hm : v ∈ lowHits G w := by rw [hL]; simp
  have e := ((mem_lowHits G w v).1 hm).1
  have hwP : w ∈ PrivateFourSlots G v := mem_filter.mpr
    ⟨(mem_fullNeighbours G v w).2 ⟨e.symm,hw⟩,by rw [hL,card_singleton]⟩
  have hpos := card_pos.mpr (show (PrivateFourSlots G v).Nonempty from ⟨w,hwP⟩)
  have h := r38c_three_clean_quartic_signatures G hc hS hC hz hv
  dsimp only at h
  refine ⟨v,hv,?_⟩
  rcases h with h | h | h
  · exact .inl ⟨h.1,h.2.1⟩
  · omega
  · exact .inr h

end Main7A2
#print axioms Main7A2.r38c_three_clean_quartic_signatures
#print axioms Main7A2.r38c_three_clean_private_four_signatures
