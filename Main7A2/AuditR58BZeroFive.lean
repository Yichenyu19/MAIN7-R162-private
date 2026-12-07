import Main7A2.AuditR58BRemoteFive
open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem B_equality_five_signature (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y v : V} (hy : y ∈ clmzB G) (hv : G.degree v = 5) :
    (∀ u, G.Adj v u → G.degree u ≠ 4) ∧
    3*(fullNeighbours G v).card + 3*(GoodFiveSlots G v).card +
      (MidFiveSlots G v).card = 12 := by
  classical
  have hy6 := ((mem_clmzB G y).1 hy).1
  have hne : v ≠ y := by intro h; rw [h,hy6] at hv; omega
  have hzero := (B_low_excess_equality hc hS hy).2 v hne
  obtain ⟨hC,hP⟩ := B_equality_no_C_or_P hc hS hy
  rw [balanced_eq_original_no_C hC] at hzero
  have h4 : ∀ u, G.Adj v u → G.degree u ≠ 4 := by
    intro u e hu
    have h := five_payment_tight_45_margin_R43 hc hu hv e.symm
    have hC' : 0 ≤ ((CNeighbours G v).card : ℚ)/8 := by positivity
    have hP' : 0 ≤ ((PNeighbours G v).card : ℚ)/2 := by positivity
    linarith
  have he := five_weighted_capacity_identity_R42 hc hv h4
  simp [CNeighbours,PNeighbours,hC,hP,hzero] at he
  have hq : 3*((fullNeighbours G v).card : ℚ) +
      3*((GoodFiveSlots G v).card : ℚ) + ((MidFiveSlots G v).card : ℚ) = 12 := by linarith
  exact ⟨h4,by exact_mod_cast hq⟩

theorem B_equality_five_four_types (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y v : V} (hy : y ∈ clmzB G) (hv : G.degree v = 5) :
    let f := (fullNeighbours G v).card
    let g := (GoodFiveSlots G v).card
    let m := (MidFiveSlots G v).card
    (f = 2 ∧ g = 2 ∧ m = 0) ∨
    (f = 3 ∧ g = 1 ∧ m = 0) ∨
    (f = 3 ∧ g = 0 ∧ m = 3) ∨
    (f = 4 ∧ g = 0 ∧ m = 0) := by
  classical
  dsimp only
  have h := (B_equality_five_signature hc hS hy hv).2
  have hf := five_full_count_ge_two_R41 hc hv
  have hd : Disjoint (GoodFiveSlots G v) (MidFiveSlots G v) := by
    apply disjoint_left.mpr
    intro w hw hm
    have h1 := (mem_filter.mp hw).2.1
    have h2 := (mem_filter.mp hm).2.1
    omega
  have hs : GoodFiveSlots G v ∪ MidFiveSlots G v ⊆ fullNeighbours G v := by
    intro w hw
    rcases mem_union.mp hw with h | h <;> exact (mem_filter.mp h).1
  have hn := card_le_card hs
  rw [card_union_of_disjoint hd] at hn
  omega

theorem B_equality_full_five_nonprivate (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y v w : V} (hy : y ∈ clmzB G) (hv : G.degree v = 5)
    (hw : w ∈ fullNeighbours G v) :
    2 ≤ (lowHits G w).card ∧ (lowHits G w).card ≤ 4 := by
  classical
  have hP := (B_equality_no_C_or_P hc hS hy).2
  obtain ⟨e,h7⟩ := (mem_fullNeighbours G v w).1 hw
  have hm := (mem_lowHits G w v).2 ⟨e.symm,by omega⟩
  have hp := card_pos.mpr (show (lowHits G w).Nonempty from ⟨v,hm⟩)
  have hn : (lowHits G w).card ≠ 1 := by
    intro h
    have hmem := (five_receiver_iff_one_on_edge hc hv hw).2 h
    rw [hP] at hmem
    simp at hmem
  have hu := full_lowHits_bound G hc h7 e.symm
  omega

/-- In a B equality counterexample, the four-full signature
is an actual star of four saturated supports. -/
theorem B_equality_four_full_saturated (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y v : V} (hy : y ∈ clmzB G) (hv : G.degree v = 5)
    (hf : (fullNeighbours G v).card = 4) :
    ∀ w ∈ fullNeighbours G v, (lowHits G w).card = 4 := by
  classical
  have h := (B_equality_five_signature hc hS hy hv).2
  have hg : (GoodFiveSlots G v).card = 0 := by omega
  have hm : (MidFiveSlots G v).card = 0 := by omega
  have hC := (B_equality_no_C_or_P hc hS hy).1
  intro w hw
  have hnC : w ∉ clmzC G := by rw [hC]; simp
  have hbounds := B_equality_full_five_nonprivate hc hS hy hv hw
  have hn2 : ¬ (lowHits G w).card ≤ 2 := by
    intro h2
    have hmem : w ∈ GoodFiveSlots G v := mem_filter.mpr ⟨hw,h2,hnC⟩
    have hp := card_pos.mpr (show (GoodFiveSlots G v).Nonempty from ⟨w,hmem⟩)
    omega
  have hn3 : (lowHits G w).card ≠ 3 := by
    intro h3
    have hmem : w ∈ MidFiveSlots G v := mem_filter.mpr ⟨hw,h3,hnC⟩
    have hp := card_pos.mpr (show (MidFiveSlots G v).Nonempty from ⟨w,hmem⟩)
    omega
  omega

theorem B_impossible_of_strict_five (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hpos : ∀ v, G.degree v = 5 → 0 < clmzCharge G v) :
    clmzB G = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hy6 := ((mem_clmzB G y).1 hy).1
  have hC := (B_equality_no_C_or_P hc hS hy).1
  have hno : ∀ v, G.degree v ≠ 5 := by
    intro v hv
    have hne : v ≠ y := by intro h; rw [h,hy6] at hv; omega
    have hzero := (B_low_excess_equality hc hS hy).2 v hne
    rw [balanced_eq_original_no_C hC] at hzero
    linarith [hpos v hv]
  have h := B_impossible_of_no_five hc hS hno
  rw [h] at hy
  simp at hy

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.B_equality_five_signature
#print axioms Main7A2.AuditSpecial.B_equality_five_four_types
#print axioms Main7A2.AuditSpecial.B_equality_full_five_nonprivate
#print axioms Main7A2.AuditSpecial.B_equality_four_full_saturated
#print axioms Main7A2.AuditSpecial.B_impossible_of_strict_five
