import Main7A2.AuditR57SmallCClosed
open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem B_balanced_eq_original {y : V} (hy : y ∈ clmzB G) :
    balancedCharge G y = clmzCharge G y := by
  have h6 := ((mem_clmzB G y).1 hy).1
  exact balancedCharge_ordinary G (by omega)
    (fun h => by have h7 := ((mem_clmzC G y).1 h).1; omega)

theorem B_low_excess_equality (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y : V} (hy : y ∈ clmzB G) :
    balancedCharge G y = 2 ∧ ∀ w, w ≠ y → balancedCharge G w = 0 := by
  classical
  have h := r33c_B_charge_ge_two hc hy
  have hb := B_balanced_eq_original hy
  have hle := balanced_vertex_le_two hc hS y
  refine ⟨by linarith,?_⟩
  intro w hw
  have hsum := balanced_subset_le_two hc hS ({y,w} : Finset V)
  rw [sum_pair hw.symm] at hsum
  have hn := balanced_charge_all_nonneg hc w
  linarith

theorem balanced_five_payment_margin (hc : SevenCritical G) {v : V}
    (hv : G.degree v = 5) :
    (CNeighbours G v).card / (28:ℚ) + (PNeighbours G v).card / (2:ℚ) ≤
      balancedCharge G v := by
  rw [balancedCharge_five G hv]
  have h := five_payment_all hc hv
  linarith

/-- The entire original C set, and every private five support,
are absent from the B equality region. No strict five-positivity
theorem is assumed. -/
theorem B_equality_no_C_or_P (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y : V} (hy : y ∈ clmzB G) :
    clmzC G = ∅ ∧ ActualFiveReceivers G = ∅ := by
  classical
  have hy6 := ((mem_clmzB G y).1 hy).1
  have hzero := (B_low_excess_equality hc hS hy).2
  have hp (v : V) (hv : G.degree v = 5) :
      (CNeighbours G v).card = 0 ∧ (PNeighbours G v).card = 0 := by
    have hne : v ≠ y := by intro h; rw [h,hy6] at hv; omega
    have h := balanced_five_payment_margin hc hv
    rw [hzero v hne] at h
    have hC : (0:ℚ) ≤ (CNeighbours G v).card := by positivity
    have hP : (0:ℚ) ≤ (PNeighbours G v).card := by positivity
    have hC' : ((CNeighbours G v).card : ℚ) = 0 := by linarith
    have hP' : ((PNeighbours G v).card : ℚ) = 0 := by linarith
    exact ⟨by exact_mod_cast hC',by exact_mod_cast hP'⟩
  constructor
  · apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨x,v,_,hv,_,eqv⟩ := all_C5_low_excess hc hS q hq
    have hm : q ∈ CNeighbours G v := mem_filter.mpr ⟨hq,eqv.symm⟩
    have hpos := card_pos.mpr (show (CNeighbours G v).Nonempty from ⟨q,hm⟩)
    have hz := (hp v hv).1
    omega
  · apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨_,_,v,hv,hL⟩ := mem_filter.mp hq
    have hm : v ∈ lowHits G q := by rw [hL]; simp
    have eqv := ((mem_lowHits G q v).1 hm).1
    have hm' : q ∈ PNeighbours G v := mem_filter.mpr ⟨hq,eqv.symm⟩
    have hpos := card_pos.mpr (show (PNeighbours G v).Nonempty from ⟨q,hm'⟩)
    have hz := (hp v hv).2
    omega

theorem no_parents_low_excess (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    parentSet G = ∅ := by
  classical
  have h := hS
  rw [defectSum_eq] at h
  unfold edgeCount vertexCount at h
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨x,hx,_⟩ := (mem_parentSet G a).1 ha
  exact no_two_at_low_excess hc (by omega) x hx

theorem balanced_eq_original_no_C (hC : clmzC G = ∅) (v : V) :
    balancedCharge G v = clmzCharge G v := by
  simp [balancedCharge,c5Supplement,CNeighbours,hC]

theorem B_equality_unique (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y q : V} (hy : y ∈ clmzB G) (hq : q ∈ clmzB G) : q = y := by
  by_contra hn
  have h := (B_low_excess_equality hc hS hy).2 q hn
  have hq' := r33c_B_charge_ge_two hc hq
  rw [B_balanced_eq_original hq] at h
  linarith

theorem B_equality_clean_adj (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y w : V} (hy : y ∈ clmzB G) (hw : w ∈ ActualClean G) :
    G.Adj w y := by
  classical
  obtain ⟨_,hw7,hL⟩ := mem_filter.mp hw
  have hy6 := ((mem_clmzB G y).1 hy).1
  have hne : w ≠ y := by intro h; rw [h,hy6] at hw7; omega
  have hC := (B_equality_no_C_or_P hc hS hy).1
  have hA := no_parents_low_excess hc hS
  have hzero := (B_low_excess_equality hc hS hy).2 w hne
  rw [balanced_eq_original_no_C hC] at hzero
  by_contra hn
  have h := clean_charge_ge_one hw7 hL (fun q e => by
    refine ⟨by rw [hA]; simp,?_,by rw [hC]; simp⟩
    intro hq
    exact hn (B_equality_unique hc hS hy hq ▸ e))
  linarith

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.B_balanced_eq_original
#print axioms Main7A2.AuditSpecial.B_low_excess_equality
#print axioms Main7A2.AuditSpecial.balanced_five_payment_margin
#print axioms Main7A2.AuditSpecial.B_equality_no_C_or_P
#print axioms Main7A2.AuditSpecial.no_parents_low_excess
#print axioms Main7A2.AuditSpecial.balanced_eq_original_no_C
#print axioms Main7A2.AuditSpecial.B_equality_unique
#print axioms Main7A2.AuditSpecial.B_equality_clean_adj
