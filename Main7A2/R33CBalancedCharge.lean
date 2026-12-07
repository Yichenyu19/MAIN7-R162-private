import Main7A2.R33CSpecialChargeGateway
import Main7A2.AuditFiveAdjustedPayment

open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]
open AuditSpecial

/-- A supplementary payment along a real five-to-C incidence.
Its size is the maximum certified individual C5 deficit. -/
def c5Supplement (v w : V) : ℚ :=
  if G.degree v = 5 ∧ w ∈ CNeighbours G v then 5/56 else 0

def balancedCharge (v : V) : ℚ :=
  clmzCharge G v - ∑ w, c5Supplement G v w + ∑ w, c5Supplement G w v

theorem c5Supplement_nonneg (v w : V) : 0 ≤ c5Supplement G v w := by
  unfold c5Supplement
  split_ifs <;> norm_num

theorem c5Supplement_out_zero {v : V} (hv : G.degree v ≠ 5) :
    (∑ w, c5Supplement G v w) = 0 := by
  simp [c5Supplement,hv]

theorem c5Supplement_in_zero {v : V} (hv : v ∉ clmzC G) :
    (∑ w, c5Supplement G w v) = 0 := by
  simp [c5Supplement,CNeighbours,hv]

theorem c5Supplement_out_five {v : V} (hv : G.degree v = 5) :
    (∑ w, c5Supplement G v w) = (5/56 : ℚ) * (CNeighbours G v).card := by
  classical
  simp only [c5Supplement,hv,true_and]
  rw [← sum_filter]
  have h : (univ.filter fun w => w ∈ CNeighbours G v) = CNeighbours G v := by ext w; simp
  rw [h]
  simp [nsmul_eq_mul,mul_comm]

theorem balancedCharge_ordinary {v : V} (h5 : G.degree v ≠ 5)
    (hC : v ∉ clmzC G) : balancedCharge G v = clmzCharge G v := by
  simp [balancedCharge,c5Supplement_out_zero G h5,c5Supplement_in_zero G hC]

theorem balancedCharge_five {v : V} (hv : G.degree v = 5) :
    balancedCharge G v = clmzCharge G v - (5/56 : ℚ) * (CNeighbours G v).card := by
  have hC : v ∉ clmzC G := by
    intro h
    have h7 := ((mem_clmzC G v).1 h).1
    omega
  simp [balancedCharge,c5Supplement_out_five G hv,c5Supplement_in_zero G hC]

theorem balancedCharge_C {v : V} (hv : v ∈ clmzC G) :
    balancedCharge G v = clmzCharge G v + ∑ w, c5Supplement G w v := by
  have h7 := ((mem_clmzC G v).1 hv).1
  have hn : G.degree v ≠ 5 := by omega
  simp [balancedCharge,c5Supplement_out_zero G hn]

theorem balancedCharge_total : (∑ v, balancedCharge G v) = ∑ v, clmzCharge G v := by
  unfold balancedCharge
  rw [sum_add_distrib,sum_sub_distrib,
    Finset.sum_comm (s := (univ : Finset V)) (t := univ)
      (f := fun v w => c5Supplement G w v)]
  ring

theorem c5Supplement_actual_owner {s y : V} (hs : G.degree s = 5)
    (hy : y ∈ clmzC G) (e : G.Adj s y) :
    (5/56 : ℚ) ≤ ∑ w, c5Supplement G w y := by
  have h : c5Supplement G s y = 5/56 := by
    simp [c5Supplement,CNeighbours,hs,hy,e]
  calc
    _ = c5Supplement G s y := h.symm
    _ ≤ _ := Finset.single_le_sum (fun w _ => c5Supplement_nonneg G w y) (mem_univ s)

/-- Every C centre has nonnegative adjusted charge, unconditionally. -/
theorem balancedCharge_C_nonneg (hc : SevenCritical G) {y : V}
    (hyC : y ∈ clmzC G) : 0 ≤ balancedCharge G y := by
  obtain ⟨hy,x,s,hxs,e,hx,f,hs⟩ := (mem_clmzC G y).1 hyC
  rw [balancedCharge_C G hyC]
  have hslo := r33c_C_second_degree_ge_three G hc hx hxs e f
  by_cases h : G.degree s = 5
  · have hcharge := r33c_C5_charge_ge_neg_five_56 G hc hx hy h e.symm f
    have hpay := c5Supplement_actual_owner G h hyC f.symm
    linarith
  have hbound := r33c_small_C_charge hc e.symm hx hy hslo (by omega) hxs.symm f
  have hpay : 0 ≤ ∑ w, c5Supplement G w y :=
    sum_nonneg (fun w _ => c5Supplement_nonneg G w y)
  by_cases h3 : G.degree s = 3 <;> simp [h3] at hbound <;> linarith

/-- The only new weighted hypothesis is weaker than the existing
one-eighth-per-special-neighbour five-payment target. -/
def FiveSupplementCapacity : Prop :=
  ∀ v, G.degree v = 5 →
    (5/56 : ℚ) * (CNeighbours G v).card ≤ clmzCharge G v

theorem balancedCharge_nonneg (hc : SevenCritical G)
    (hfour : ∀ v, G.degree v = 4 → 0 ≤ clmzCharge G v)
    (hfive : FiveSupplementCapacity G) : ∀ v, 0 ≤ balancedCharge G v := by
  intro v
  by_cases hC : v ∈ clmzC G
  · exact balancedCharge_C_nonneg G hc hC
  by_cases h5 : G.degree v = 5
  · rw [balancedCharge_five G h5]
    exact sub_nonneg.mpr (hfive v h5)
  rw [balancedCharge_ordinary G h5 hC]
  have hlo := critical_min_degree_two G hc v
  have hhi := hc.max_degree_le v
  have hcases : G.degree v = 2 ∨ G.degree v = 3 ∨ G.degree v = 4 ∨
      G.degree v = 6 ∨ G.degree v = 7 := by omega
  rcases hcases with h | h | h | h | h
  · rw [clmzCharge_two_zero G hc h]
  · rw [clmzCharge_three_zero G hc h]
  · exact hfour v h
  · by_cases hB : v ∈ clmzB G
    · exact le_trans (by norm_num) (r33c_B_charge_ge_two hc hB)
    · exact clmzCharge_six_not_B_nonneg G h hB
  · by_cases hA : v ∈ parentSet G
    · exact r31c_parent_nonneg G hc hA
    · exact ordinary_full_nonneg G hc h hA hC

theorem fiveSupplementCapacity_of_eighth
    (hfive : ∀ v, G.degree v = 5 →
      (CNeighbours G v).card / (8 : ℚ) ≤ clmzCharge G v) :
    FiveSupplementCapacity G := by
  intro v hv
  have hn : 0 ≤ ((CNeighbours G v).card : ℚ) := by positivity
  have h := hfive v hv
  linarith

end Main7A2
#print axioms Main7A2.balancedCharge_total
#print axioms Main7A2.balancedCharge_C_nonneg
#print axioms Main7A2.balancedCharge_nonneg
#print axioms Main7A2.fiveSupplementCapacity_of_eighth
