import Main7A2.AuditC5JointReceiverBudget

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The exact outgoing charge of an actual C5 centre. -/
theorem C5_total_send (hc : SevenCritical G)
    {x y s : V} (e : G.Adj x y) (hx : G.degree x = 3)
    (hy : G.degree y = 7) (hs : G.degree s = 5) (f : G.Adj y s) :
    (∑ w, clmzSend G y w) = 3/2 := by
  classical
  have hne : s ≠ x := by intro h; rw [h,hx] at hs; omega
  have hp := special_lowHits_pair hc e hx hy (by omega) hne f
  have hcard : (lowHits G y).card = 2 := by rw [hp,card_pair hne.symm]
  have hsend (w : V) : clmzSend G y w =
      (if w = x then (1 : ℚ) else 0) + (if w = s then (1/2 : ℚ) else 0) := by
    by_cases hwx : w = x
    · subst w
      simp [clmzSend,e.symm,hy,hx,hcard,hne.symm]
    · by_cases hws : w = s
      · subst w
        norm_num [clmzSend,f,hy,hs,hcard,hwx]
      · by_cases g : G.Adj y w
        · have hn : w ∉ lowHits G y := by simp [hp,hwx,hws]
          have hgt : 5 < G.degree w := by
            by_contra h
            exact hn ((mem_lowHits G y w).2 ⟨g,by omega⟩)
          have h2 : G.degree w ≠ 2 := by omega
          have h3 : G.degree w ≠ 3 := by omega
          have h4 : G.degree w ≠ 4 := by omega
          have h5 : G.degree w ≠ 5 := by omega
          simp [clmzSend,g,hy,hcard,hwx,hws,h2,h3,h4,h5]
        · simp [clmzSend,g,hwx,hws]
  simp_rw [hsend]
  rw [sum_add_distrib]
  norm_num

theorem C5_charge_ge_clean_receipts (hc : SevenCritical G) (h5 : AllC5 G)
    {y : V} (hy : y ∈ clmzC G) :
    -3/8 + ∑ w ∈ ActualClean G, clmzSend G w y ≤ clmzCharge G y := by
  classical
  obtain ⟨x,s,hx,hs,e,f⟩ := h5 y hy
  have hy7 := ((mem_clmzC G y).1 hy).1
  have hsend := C5_total_send hc e hx hy7 hs f
  have hpay : clmzSend G s y = 1/8 := by norm_num [clmzSend,f.symm,hs,hy7,hy]
  have hns : s ∉ ActualClean G := by
    intro h
    have h7 := (mem_filter.mp h).2.1
    omega
  have hrecv : (∑ w ∈ insert s (ActualClean G), clmzSend G w y) ≤ ∑ w, clmzSend G w y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun w _ _ => clmzSend_nonneg G w y)
  rw [sum_insert hns,hpay] at hrecv
  unfold clmzCharge
  rw [hy7,hsend]
  norm_num
  linarith

/-- In the absence of A and B, a clean vertex's contribution
together with its actual outgoing C payments is at least one. -/
theorem clean_charge_plus_C_payments
    (hA : parentSet G = ∅) (hB : clmzB G = ∅)
    {w : V} (hw : w ∈ ActualClean G) :
    1 ≤ clmzCharge G w + ∑ y ∈ clmzC G, clmzSend G w y := by
  classical
  obtain ⟨_,hw7,hL⟩ := mem_filter.mp hw
  have hz (v : V) (hn : v ∉ clmzC G) : clmzSend G w v = 0 := by
    by_cases e : G.Adj w v <;> simp [clmzSend,e,hw7,hL,hA,hB,hn]
  have hsend : (∑ v, clmzSend G w v) = ∑ v ∈ clmzC G, clmzSend G w v := by
    symm
    exact sum_subset (subset_univ _) (fun v _ hn => hz v hn)
  have hr : 0 ≤ ∑ v, clmzSend G v w :=
    sum_nonneg (fun v _ => clmzSend_nonneg G v w)
  unfold clmzCharge
  rw [hw7,hsend]
  norm_num
  linarith

/-- Actual combined charge of C5 centres and all clean vertices.
Shared donors are cancelled at the payment level, not counted twice. -/
theorem C5_clean_joint_charge (hc : SevenCritical G) (h5 : AllC5 G)
    (hA : parentSet G = ∅) (hB : clmzB G = ∅) :
    ((ActualClean G).card : ℚ) - 3/8 * ((clmzC G).card : ℚ) ≤
      (∑ y ∈ clmzC G, clmzCharge G y) + ∑ w ∈ ActualClean G, clmzCharge G w := by
  classical
  have hC := sum_le_sum (s := clmzC G)
    (fun y hy => C5_charge_ge_clean_receipts hc h5 hy)
  rw [sum_add_distrib] at hC
  have hZ := sum_le_sum (s := ActualClean G)
    (fun w hw => clean_charge_plus_C_payments hA hB hw)
  rw [sum_add_distrib] at hZ
  have he : (∑ y ∈ clmzC G, ∑ w ∈ ActualClean G, clmzSend G w y) =
      ∑ w ∈ ActualClean G, ∑ y ∈ clmzC G, clmzSend G w y := sum_comm
  rw [he] at hC
  simp only [sum_const,nsmul_eq_mul] at hC hZ
  linarith

/-- Transfer the precise five-payment lower bound and the nonnegative
remaining vertices to an integer C5 budget. The five bound is an
explicit unsolved premise, not a replacement discharging function. -/
theorem C5_budget_of_five_payment (hc : SevenCritical G) (h5 : AllC5 G)
    (hA : parentSet G = ∅) (hB : clmzB G = ∅) (hS : defectSum G ≤ 2)
    (hfive : ((clmzC G).card : ℚ)/8 + ((ActualFiveReceivers G).card : ℚ)/2 ≤
      ∑ v ∈ univ.filter (fun v => G.degree v = 5), clmzCharge G v)
    (hother : ∀ v, v ∉ clmzC G → v ∉ ActualClean G →
      G.degree v ≠ 5 → 0 ≤ clmzCharge G v) :
    24 * ((ActualClean G).card : ℤ) - 6 * ((clmzC G).card : ℤ) +
      12 * ((ActualFiveReceivers G).card : ℤ) ≤ 48 := by
  classical
  let C := clmzC G
  let Z := ActualClean G
  let F := (univ : Finset V).filter (fun v => G.degree v = 5)
  have hCZ : Disjoint C Z := by
    apply disjoint_left.mpr
    intro v hv hz
    obtain ⟨x,s,hx,hs,e,f⟩ := h5 v hv
    have hm : x ∈ lowHits G v := (mem_lowHits G v x).2 ⟨e.symm,by omega⟩
    have hpos := card_pos.mpr (show (lowHits G v).Nonempty from ⟨x,hm⟩)
    have h0 := (mem_filter.mp hz).2.2
    omega
  have hUF : Disjoint (C ∪ Z) F := by
    apply disjoint_left.mpr
    intro v hv hf
    have hdeg := (mem_filter.mp hf).2
    rcases mem_union.mp hv with hv | hv
    · have h7 := ((mem_clmzC G v).1 hv).1
      omega
    · have h7 := (mem_filter.mp hv).2.1
      omega
  have hsum : (∑ v ∈ C, clmzCharge G v) + (∑ v ∈ Z, clmzCharge G v) +
      ∑ v ∈ F, clmzCharge G v ≤ ∑ v, clmzCharge G v := by
    rw [← sum_union hCZ,← sum_union hUF]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro v _ hn
    have hC : v ∉ C := fun h => hn (mem_union_left F (mem_union_left Z h))
    have hZ : v ∉ Z := fun h => hn (mem_union_left F (mem_union_right C h))
    have hF : G.degree v ≠ 5 := fun h => hn (mem_union_right (C ∪ Z) (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact hother v hC hZ hF
  have htotal := pure_charge_total_le_two hS
  have hCZq := C5_clean_joint_charge hc h5 hA hB
  change (C.card : ℚ)/8 + ((ActualFiveReceivers G).card : ℚ)/2 ≤ ∑ v ∈ F, clmzCharge G v at hfive
  change (Z.card : ℚ) - 3/8 * (C.card : ℚ) ≤
    (∑ y ∈ C, clmzCharge G y) + ∑ w ∈ Z, clmzCharge G w at hCZq
  have hq : 24 * (Z.card : ℚ) - 6 * (C.card : ℚ) +
      12 * ((ActualFiveReceivers G).card : ℚ) ≤ 48 := by linarith
  exact_mod_cast hq

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.C5_total_send
#print axioms Main7A2.AuditSpecial.C5_charge_ge_clean_receipts
#print axioms Main7A2.AuditSpecial.clean_charge_plus_C_payments
#print axioms Main7A2.AuditSpecial.C5_clean_joint_charge
#print axioms Main7A2.AuditSpecial.C5_budget_of_five_payment
