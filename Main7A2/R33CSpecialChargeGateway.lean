import Main7A2.R33CBChargeClosed
import Main7A2.R33CSmallCCharge
import Main7A2.R31CParentChargeClosed
import Main7A2.AuditSpecialFivePhysicalBound

open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]
open AuditSpecial

/-- Exact residual: only the second low neighbour of degree five
remains in the C contract. Two-degree second neighbours are impossible. -/
theorem r33c_C_second_degree_ge_three (hc : SevenCritical G)
    {x y s : V} (hx : G.degree x = 3) (hxs : x ≠ s)
    (e : G.Adj y x) (f : G.Adj y s) : 3 ≤ G.degree s := by
  have hmin := critical_min_degree_two G hc s
  by_contra h
  have hs : G.degree s = 2 := by omega
  have hp := parent_lowHits_singleton G hc hs f.symm
  have hm : x ∈ lowHits G y := (mem_lowHits G y x).2 ⟨e,by omega⟩
  rw [hp,mem_singleton] at hm
  exact hxs hm

def C5Nonneg : Prop :=
  ∀ x y s : V, G.degree x = 3 → G.degree y = 7 → G.degree s = 5 →
    G.Adj x y → G.Adj y s → 0 ≤ clmzCharge G y

theorem r33c_C_nonneg_of_C5 (hc : SevenCritical G) (h5 : C5Nonneg G)
    {y : V} (hyC : y ∈ clmzC G) : 0 ≤ clmzCharge G y := by
  obtain ⟨hy,x,s,hxs,e,hx,f,hs⟩ := (mem_clmzC G y).1 hyC
  have hslo := r33c_C_second_degree_ge_three G hc hx hxs e f
  by_cases h : G.degree s = 5
  · exact h5 x y s hx hy h e.symm f
  have hbound := r33c_small_C_charge hc e.symm hx hy hslo (by omega) hxs.symm f
  by_cases h3 : G.degree s = 3 <;> simp [h3] at hbound <;> linarith

theorem r33c_nonneg_of_residual (hc : SevenCritical G)
    (hfour : ∀ v, G.degree v = 4 → 0 ≤ clmzCharge G v)
    (hfive : ∀ v, G.degree v = 5 → 0 ≤ clmzCharge G v)
    (hC5 : C5Nonneg G) : ∀ v, 0 ≤ clmzCharge G v :=
  r31c_nonneg_of_residual G hc hfour hfive
    (fun _ h => le_trans (by norm_num) (r33c_B_charge_ge_two hc h))
    (fun _ h => r33c_C_nonneg_of_C5 G hc hC5 h)

theorem r33c_no_two_of_residual (hc : SevenCritical G)
    (hfour : ∀ v, G.degree v = 4 → 0 ≤ clmzCharge G v)
    (hfive : ∀ v, G.degree v = 5 → 0 ≤ clmzCharge G v)
    (hC5 : C5Nonneg G)
    (hexcess : 2 * (G.edgeFinset.card : ℤ) - 6 * (Fintype.card V : ℤ) ≤ 2) :
    ∀ x, G.degree x ≠ 2 :=
  r30c_no_degree_two_of_charge hc (r33c_nonneg_of_residual G hc hfour hfive hC5) hexcess

/-- C5 with two clean donors: preserve the genuine negative lower bound,
rather than silently assuming the third receiver is clean. -/
theorem r33c_C5_charge_of_clean_count (hc : SevenCritical G)
    {x y s : V} (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s = 5) (e : G.Adj x y) (f : G.Adj y s)
    (D : Finset V)
    (hD : ∀ w ∈ D, G.Adj y w ∧ G.degree w = 7 ∧
      (lowHits G w).card = 0) :
    (D.card : ℚ)/7 - 3/8 ≤ clmzCharge G y := by
  have hxs : x ≠ s := by intro h; rw [h,hs] at hx; omega
  have hC : y ∈ clmzC G := (mem_clmzC G y).2 ⟨hy,x,s,hxs,e.symm,hx,f,by omega⟩
  have hsD : s ∉ D := by
    intro h
    have h7 := (hD s h).2.1
    omega
  have hr : (D.card : ℚ)/7 ≤ ∑ w ∈ D, clmzSend G w y := by
    calc
      _ = ∑ _w ∈ D, (1/7 : ℚ) := by simp [div_eq_mul_inv,nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro w hw
        obtain ⟨ew,hw7,hL⟩ := hD w hw
        exact clean_C_send_bound hc hw7 hL hC ew.symm
          (clean_C_hit_cap_seven hc hw7 hL hC ew.symm) (by decide)
  have hpay : clmzSend G s y = 1/8 := by norm_num [clmzSend,f.symm,hs,hy,hC]
  have hrecv : (∑ w ∈ insert s D, clmzSend G w y) ≤ ∑ w, clmzSend G w y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => clmzSend_nonneg G w y)
  rw [sum_insert hsD,hpay] at hrecv
  unfold clmzCharge
  rw [hy,C5_total_send hc e hx hy hs f]
  norm_num
  linarith

theorem r33c_C5_charge_ge_neg_five_56 (hc : SevenCritical G)
    {x y s : V} (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s = 5) (e : G.Adj x y) (f : G.Adj y s) :
    -(5/56 : ℚ) ≤ clmzCharge G y := by
  have hne : s ≠ x := by intro h; rw [h,hx] at hs; omega
  obtain ⟨D,hD,hdata⟩ := C5_two_clean_donors hc e hx hy hs hne f
  have h := r33c_C5_charge_of_clean_count G hc hx hy hs e f D hdata
  have hq : (2 : ℚ) ≤ (D.card : ℚ) := by exact_mod_cast hD
  linarith

end Main7A2
#print axioms Main7A2.r33c_nonneg_of_residual
#print axioms Main7A2.r33c_no_two_of_residual
#print axioms Main7A2.r33c_C5_charge_ge_neg_five_56
