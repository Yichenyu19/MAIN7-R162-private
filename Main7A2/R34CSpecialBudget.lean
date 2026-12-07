import Main7A2.R34CFivePaymentClosed
open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]
open AuditSpecial

theorem r34c_balanced_total_le_two
    (hS : defectSum G ≤ 2) : (∑ v, balancedCharge G v) ≤ 2 := by
  rw [balancedCharge_total G]
  exact pure_charge_total_le_two hS

theorem r34c_balanced_five_strong (hc : SevenCritical G) {x : V}
    (hx : G.degree x = 5) :
    (CNeighbours G x).card / (28 : ℚ) + (PNeighbours G x).card / (2 : ℚ)
      ≤ balancedCharge G x := by
  rw [balancedCharge_five G hx]
  have h := all_five_payment hc x hx
  linarith

theorem r34c_balanced_B_ge_two (hc : SevenCritical G) {y : V}
    (hy : y ∈ clmzB G) : 2 ≤ balancedCharge G y := by
  have h6 := ((mem_clmzB G y).1 hy).1
  have hnC : y ∉ clmzC G := by
    intro h
    have h7 := ((mem_clmzC G y).1 h).1
    omega
  rw [balancedCharge_ordinary G (by omega : G.degree y ≠ 5) hnC]
  exact r33c_B_charge_ge_two hc hy

theorem r34c_no_double_cubic_C (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y s : V} (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s = 3) (hne : s ≠ x) (e : G.Adj x y) (f : G.Adj y s) : False := by
  classical
  have hC : y ∈ clmzC G := (mem_clmzC G y).2 ⟨hy,x,s,hne.symm,e.symm,hx,f,by omega⟩
  have h := r33c_small_C_charge hc e hx hy (by omega) (by omega) hne f
  rw [if_pos hs] at h
  have hpay : 0 ≤ ∑ w, c5Supplement G w y := sum_nonneg (fun w _ => c5Supplement_nonneg G w y)
  have hb : 4 ≤ balancedCharge G y := by rw [balancedCharge_C G hC]; linarith
  have hle : balancedCharge G y ≤ ∑ w, balancedCharge G w :=
    single_le_sum (fun w _ => r34c_balanced_nonneg G hc w) (mem_univ y)
  have ht := r34c_balanced_total_le_two G hS
  linarith

theorem r34c_B_equality (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y : V} (hy : y ∈ clmzB G) :
    balancedCharge G y = 2 ∧ ∀ w, w ≠ y → balancedCharge G w = 0 := by
  classical
  have h2 := r34c_balanced_B_ge_two G hc hy
  have ht := r34c_balanced_total_le_two G hS
  have hle : balancedCharge G y ≤ ∑ w, balancedCharge G w :=
    single_le_sum (fun w _ => r34c_balanced_nonneg G hc w) (mem_univ y)
  refine ⟨by linarith,?_⟩
  intro w hw
  have h : (∑ z ∈ ({y,w} : Finset V), balancedCharge G z) ≤ ∑ z, balancedCharge G z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => r34c_balanced_nonneg G hc z)
  rw [sum_pair hw.symm] at h
  have hn := r34c_balanced_nonneg G hc w
  linarith

theorem r34c_B_unique (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y w : V} (hy : y ∈ clmzB G) (hw : w ∈ clmzB G) : w = y := by
  by_contra hn
  have h := (r34c_B_equality G hc hS hy).2 w hn
  have h2 := r34c_balanced_B_ge_two G hc hw
  linarith

/-- In the low-excess domain B and C are globally mutually exclusive.
Even a zero adjusted C5 charge has a strictly positive actual owner. -/
theorem r34c_no_C_of_B (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y : V} (hyB : y ∈ clmzB G) : clmzC G = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro q hqC
  obtain ⟨hq,x,s,hxs,eqx,hx,eqs,hs⟩ := (mem_clmzC G q).1 hqC
  have hy6 := ((mem_clmzB G y).1 hyB).1
  have hqy : q ≠ y := by intro h; rw [h,hy6] at hq; omega
  have hz := (r34c_B_equality G hc hS hyB).2
  have hslo := r33c_C_second_degree_ge_three G hc hx hxs eqx eqs
  by_cases hs5 : G.degree s = 5
  · have hsy : s ≠ y := by intro h; rw [h,hy6] at hs5; omega
    have hm : q ∈ CNeighbours G s := mem_filter.mpr ⟨hqC,eqs.symm⟩
    have hpos : 0 < (CNeighbours G s).card := card_pos.mpr ⟨q,hm⟩
    have hpq : (0 : ℚ) < (CNeighbours G s).card := by exact_mod_cast hpos
    have hp : (0 : ℚ) ≤ (PNeighbours G s).card := by positivity
    have hb := r34c_balanced_five_strong G hc hs5
    have he := hz s hsy
    linarith
  have hsmall := r33c_small_C_charge hc eqx.symm hx hq hslo (by omega) hxs.symm eqs
  have hpay : 0 ≤ ∑ w, c5Supplement G w q := sum_nonneg (fun w _ => c5Supplement_nonneg G w q)
  have he := hz q hqy
  rw [balancedCharge_C G hqC] at he
  by_cases hs3 : G.degree s = 3 <;> simp [hs3] at hsmall <;> linarith

end Main7A2
#print axioms Main7A2.r34c_balanced_five_strong
#print axioms Main7A2.r34c_no_double_cubic_C
#print axioms Main7A2.r34c_B_equality
#print axioms Main7A2.r34c_B_unique
#print axioms Main7A2.r34c_no_C_of_B
