import Main7A2.R36COwnerTerminalClosed
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- Retain the exact cubic count in the two-clean terminal. -/
theorem r37c_two_clean_signatures (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hC : (clmzC G).Nonempty) (hz : (ActualClean G).card = 2) :
    let k := (clmzC G).card
    let p := (ActualFiveReceivers G).card
    let g := (degreeClass G 3).card
    (p = 1 ∧ k = 2 ∧ 2 ≤ g ∧ g ≤ 5) ∨
    (p = 1 ∧ k = 3 ∧ 3 ≤ g ∧ g ≤ 4) ∨
    (p = 1 ∧ k = 4 ∧ g = 4) ∨
    (p = 2 ∧ k = 4 ∧ 4 ≤ g ∧ g ≤ 6) ∨
    (p = 2 ∧ k = 5 ∧ g = 5) ∨
    (p = 3 ∧ k = 6 ∧ g = 6) := by
  dsimp only
  obtain ⟨hk1,hk2,hp,hpk⟩ := r35c_two_clean_terminal G hc hS hC hz
  have hg := r35c_C_count_le_cubics G hc hS (r36c_CubicSpecialUnique G hc hS)
  have hslots := r35c_C5_joint_actual G hc hS hC
  omega

/-- In either residual terminal all clean vertices are adjacent
to every special centre, using only real receiver incidences. -/
theorem r37c_terminal_clean_complete (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hC : (clmzC G).Nonempty) {y w : V}
    (hy : y ∈ clmzC G) (hw : w ∈ ActualClean G) : G.Adj y w := by
  classical
  have ht := r36c_C5_terminal_closed G hc hS hC
  dsimp only at ht
  have hlow : ((ActualClean G).card : ℤ) ≤ neighboursIn G (ActualClean G) y := by
    rcases ht with h | h
    · have h' := C5_actual_clean_ge_two hc (r34c_all_C5 hc hS) hy
      omega
    · have hp : ActualFiveReceivers G = ∅ := card_eq_zero.mp h.2.2.1
      have h' := C5_actual_receivers_ge_three hc (r34c_all_C5 hc hS) hy
      rw [hp,union_empty] at h'
      omega
  rw [r35c_neighboursIn_card] at hlow
  have he : (ActualClean G).filter (G.Adj y) = ActualClean G :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  exact (mem_filter.mp (show w ∈ (ActualClean G).filter (G.Adj y) from he.symm ▸ hw)).2

/-- The three-clean branch occupies at least twenty of the twenty-one
physical clean slots with cubic supports. -/
theorem r37c_three_clean_slots (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hC : (clmzC G).Nonempty) (hz : (ActualClean G).card = 3) :
    20 ≤ edgesBetween G (cubicSupports G) (ActualClean G) ∧
      edgesBetween G (cubicSupports G) (ActualClean G) ≤ 21 := by
  classical
  have ht := r36c_C5_terminal_closed G hc hS hC
  dsimp only at ht
  have h := ht.resolve_left (fun h => by omega)
  obtain ⟨_,hk,hp,hg⟩ := h
  have hp0 : ActualFiveReceivers G = ∅ := card_eq_zero.mp hp
  let C := clmzC G
  let L := privateCubicSupports G
  let Z := ActualClean G
  have hL := r35c_private_cubic_slots G hc hS (r34c_B_empty_of_C G hc hS hC)
  have hdis : Disjoint C L := by
    apply disjoint_left.mpr
    intro v hv hl
    exact (mem_sdiff.mp hl).2 hv
  have hU : C ∪ L = cubicSupports G := by
    ext v
    simp only [C,L,privateCubicSupports,mem_union,mem_sdiff]
    have hsub := r35c_C_subset_cubicSupports G
    constructor
    · rintro (h | h)
      · exact hsub h
      · exact h.1
    · intro h
      by_cases h' : v ∈ clmzC G
      · exact Or.inl h'
      · exact Or.inr ⟨h,h'⟩
  have hcslot : 3 * (C.card : ℤ) ≤ edgesBetween G C Z := by
    unfold edgesBetween
    have hh := sum_le_sum (s := C) (fun y hy => C5_actual_receivers_ge_three hc (r34c_all_C5 hc hS) hy)
    simpa [Z,hp0,mul_comm] using hh
  have hlslot : (L.card : ℤ) ≤ edgesBetween G L Z := by
    unfold edgesBetween
    have hh := sum_le_sum (s := L) (fun y hy => r35c_private_cubic_receiver G hc hy)
    simpa [Z,hp0] using hh
  have hsum : edgesBetween G (cubicSupports G) Z = edgesBetween G C Z + edgesBetween G L Z := by
    rw [← hU]
    unfold edgesBetween
    exact sum_union hdis
  have hcap : edgesBetween G (cubicSupports G) Z ≤ 21 := by
    rw [edgesBetween_comm G]
    unfold edgesBetween
    have hh := sum_le_sum (s := Z) (fun w hw => show neighboursIn G (cubicSupports G) w ≤ (7:ℤ) from by
      have hw7 := (mem_filter.mp hw).2.1
      have hsub : (cubicSupports G).filter (G.Adj w) ⊆ G.neighborFinset w := by
        intro v hv
        exact (G.mem_neighborFinset w v).2 (mem_filter.mp hv).2
      have hh := card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree,hw7] at hh
      rw [r35c_neighboursIn_card]
      omega)
    simp only [sum_const,nsmul_eq_mul] at hh
    change Z.card = 3 at hz
    rw [hz] at hh
    omega
  change L.card + C.card = 3*(degreeClass G 3).card at hL
  change C.card = 4 at hk
  change 20 ≤ edgesBetween G (cubicSupports G) Z ∧ _ 
  constructor <;> omega

end Main7A2
#print axioms Main7A2.r37c_two_clean_signatures
#print axioms Main7A2.r37c_terminal_clean_complete
#print axioms Main7A2.r37c_three_clean_slots
