import Main7A2.R38CDoubleReceiver
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- A three-clean counterexample must have a private quartic
support. All other receiver obstructions have been eliminated. -/
theorem r38c_three_clean_requires_private_four (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 3) :
    ∃ w z, G.degree w = 7 ∧ G.degree z = 4 ∧ lowHits G w = {z} := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨hk,hp,hg⟩ := r38c_three_clean_parameters G hc hS hC hz
  have hp0 : ActualFiveReceivers G = ∅ := card_eq_zero.mp hp
  have hS' := hS
  rw [defectSum_eq] at hS'
  unfold edgeCount vertexCount at hS'
  have hn2 := r34c_no_two G hc hS'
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
  have hlower (y : V) (hy : y ∈ L) : 2 ≤ neighboursIn G Z y := by
    obtain ⟨hy7,hypos⟩ := mem_filter.mp (mem_sdiff.mp hy).1
    rw [r35c_neighboursIn_card] at hypos
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((degreeClass G 3).filter (G.Adj y)).card by omega)
    obtain ⟨hx3,eyx⟩ := mem_filter.mp hx
    have h := AuditReceiver.General.r38c_two_receivers_of_no_private_four hc eyx.symm
      ((mem_degreeClass G x 3).1 hx3) ((mem_degreeClass G y 7).1 hy7) hn2 hn
    simpa [Z,hp0] using h
  have hlslot : 2 * (L.card : ℤ) ≤ edgesBetween G L Z := by
    unfold edgesBetween
    have hh := sum_le_sum (s := L) hlower
    simpa [mul_comm] using hh
  have hsum : edgesBetween G (cubicSupports G) Z = edgesBetween G C Z + edgesBetween G L Z := by
    rw [← hU]
    unfold edgesBetween
    exact sum_union hdis
  have hcap := (r37c_three_clean_slots G hc hS hC hz).2
  change edgesBetween G (cubicSupports G) Z ≤ 21 at hcap
  change L.card + C.card = 3*(degreeClass G 3).card at hL
  change C.card = 4 at hk
  omega

end Main7A2
#print axioms Main7A2.r38c_three_clean_requires_private_four
