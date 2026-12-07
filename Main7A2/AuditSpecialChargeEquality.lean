import Main7A2.AuditSpecialPureCharge

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem pure_nonneg (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (hex : PureCleanExclusive G) (v : V) : 0 ≤ clmzCharge G v := by
  classical
  rcases hd v with h3 | h6 | h7
  · rw [clmzCharge_three_zero G hc h3]
  · by_cases hb : v ∈ clmzB G
    · have h := pure_B_charge_ge_two hc hd hex hb
      linarith
    · exact clmzCharge_six_not_B_nonneg G h6 hb
  · by_cases hL : (lowHits G v).card = 0
    · exact clmzCharge_clean_nonneg G h7 hL
    · by_cases hC : v ∈ clmzC G
      · have h := pure_C_charge_ge_four hc hd hex hC
        linarith
      · have hcard : (lowHits G v).card ≤ 1 := by
          apply Finset.card_le_one.mpr
          intro x hx z hz
          by_contra hn
          obtain ⟨ex,hxle⟩ := (mem_lowHits G v x).1 hx
          obtain ⟨ez,hzle⟩ := (mem_lowHits G v z).1 hz
          have hx3 : G.degree x = 3 := by rcases hd x with h | h | h <;> omega
          exact hC ((mem_clmzC G v).2 ⟨h7,x,z,hn,ex,hx3,ez,hzle⟩)
        have hsend := pure_nonclean_total_send hd (.inr h7) hL
        have hrecv : 0 ≤ ∑ w, clmzSend G w v :=
          Finset.sum_nonneg (fun w _ => clmzSend_nonneg G w v)
        have hcard' : ((lowHits G v).card : ℚ) ≤ 1 := by exact_mod_cast hcard
        unfold clmzCharge
        rw [h7,hsend]
        norm_num
        linarith

theorem pure_charge_total_le_two (hS : defectSum G ≤ 2) :
    (∑ v, clmzCharge G v) ≤ 2 := by
  rw [clmzCharge_total]
  rw [defectSum_eq] at hS
  unfold edgeCount vertexCount at hS
  exact_mod_cast hS

theorem pure_no_C (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (hex : PureCleanExclusive G) (hS : defectSum G ≤ 2) :
    ∀ v, v ∉ clmzC G := by
  classical
  intro v hv
  have h4 := pure_C_charge_ge_four hc hd hex hv
  have h := pure_charge_total_le_two hS
  have hvle : clmzCharge G v ≤ ∑ w, clmzCharge G w :=
    Finset.single_le_sum (f := clmzCharge G) (fun w _ => pure_nonneg hc hd hex w)
      (mem_univ v)
  linarith

/-- A B centre must exhaust the entire available charge in the pure
region. Every other physical vertex has final charge zero. -/
theorem pure_B_equality (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (hex : PureCleanExclusive G) (hS : defectSum G ≤ 2)
    {v : V} (hv : v ∈ clmzB G) :
    clmzCharge G v = 2 ∧ ∀ w, w ≠ v → clmzCharge G w = 0 := by
  classical
  have h2 := pure_B_charge_ge_two hc hd hex hv
  have ht := pure_charge_total_le_two hS
  have hvle : clmzCharge G v ≤ ∑ w, clmzCharge G w :=
    Finset.single_le_sum (f := clmzCharge G) (fun w _ => pure_nonneg hc hd hex w)
      (mem_univ v)
  refine ⟨by linarith,?_⟩
  intro w hw
  have h : (∑ z ∈ ({v,w} : Finset V), clmzCharge G z) ≤ ∑ z, clmzCharge G z :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun z _ _ => pure_nonneg hc hd hex z)
  rw [sum_pair hw.symm] at h
  have hn := pure_nonneg hc hd hex w
  linarith

theorem pure_B_unique (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (hex : PureCleanExclusive G) (hS : defectSum G ≤ 2)
    {v w : V} (hv : v ∈ clmzB G) (hw : w ∈ clmzB G) : w = v := by
  by_contra hn
  have h := (pure_B_equality hc hd hex hS hv).2 w hn
  have h2 := pure_B_charge_ge_two hc hd hex hw
  linarith

/-- With no adjacent special centre a genuinely clean vertex keeps at
least its initial unit. -/
theorem clean_charge_ge_one {w : V} (hw : G.degree w = 7) (hL : (lowHits G w).card = 0)
    (hno : ∀ v, G.Adj w v → v ∉ parentSet G ∧ v ∉ clmzB G ∧ v ∉ clmzC G) :
    1 ≤ clmzCharge G w := by
  classical
  have hs : ∀ v, clmzSend G w v = 0 := by
    intro v
    by_cases e : G.Adj w v
    · obtain ⟨ha,hb,hc⟩ := hno v e
      simp [clmzSend,e,hw,hL,ha,hb,hc]
    · simp [clmzSend,e]
  have hrecv : 0 ≤ ∑ v, clmzSend G v w :=
    Finset.sum_nonneg (fun v _ => clmzSend_nonneg G v w)
  unfold clmzCharge
  simp [hw,hs]
  linarith

theorem pure_clean_adj_B (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (hex : PureCleanExclusive G) (hS : defectSum G ≤ 2)
    {v w : V} (hv : v ∈ clmzB G) (hw : G.degree w = 7)
    (hL : (lowHits G w).card = 0) : G.Adj w v := by
  classical
  by_contra h
  have hv6 := ((mem_clmzB G v).1 hv).1
  have hne : w ≠ v := by intro he; rw [he,hv6] at hw; omega
  have hz := (pure_B_equality hc hd hex hS hv).2 w hne
  have hp := clean_charge_ge_one hw hL (fun q eq => by
    refine ⟨?_,?_,pure_no_C hc hd hex hS q⟩
    · intro ha
      obtain ⟨x,hx,_⟩ := (mem_parentSet G q).1 ha
      rcases hd x with hh | hh | hh <;> omega
    · intro hb
      have he := pure_B_unique hc hd hex hS hv hb
      exact h (he ▸ eq))
  linarith

/-- Under the donor uniqueness contract, existence of B forces the
entire clean full vertex set to have at most three physical vertices. -/
theorem pure_clean_card_le_three (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (hex : PureCleanExclusive G) (hS : defectSum G ≤ 2)
    {v : V} (hv : v ∈ clmzB G) :
    ((univ : Finset V).filter (fun w => G.degree w = 7 ∧ (lowHits G w).card = 0)).card ≤ 3 := by
  classical
  let D := (univ : Finset V).filter (fun w => G.degree w = 7 ∧ (lowHits G w).card = 0)
  obtain ⟨hv6,x,e,hx⟩ := (mem_clmzB G v).1 hv
  have hlow : x ∈ lowHits G v := (mem_lowHits G v x).2 ⟨e,by omega⟩
  have hne := card_ne_zero.mpr (show (lowHits G v).Nonempty from ⟨x,hlow⟩)
  have hb := pure_lowHits_bound hc hd (show (lowHits G v).Nonempty from ⟨x,hlow⟩)
  have hcard : (lowHits G v).card = 1 := by omega
  have hsend := pure_nonclean_total_send hd (.inl hv6) hne
  have hrecv : (D.card : ℚ) ≤ ∑ w, clmzSend G w v := by
    calc
      _ = ∑ w ∈ D, clmzSend G w v := by
        rw [show (∑ w ∈ D, clmzSend G w v) = ∑ _w ∈ D, (1 : ℚ) from by
          apply Finset.sum_congr rfl
          intro w hw
          obtain ⟨_,hw7,hL⟩ := mem_filter.mp hw
          exact pure_clean_send_one hex hw7 hL (pure_clean_adj_B hc hd hex hS hv hw7 hL) (.inl hv)]
        simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun w _ _ => clmzSend_nonneg G w v)
  have hq := (pure_B_equality hc hd hex hS hv).1
  unfold clmzCharge at hq
  rw [hv6,hsend,hcard] at hq
  norm_num at hq
  have hD : (D.card : ℚ) ≤ 3 := by linarith
  exact_mod_cast hD

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.pure_nonneg
#print axioms Main7A2.AuditSpecial.pure_charge_total_le_two
#print axioms Main7A2.AuditSpecial.pure_no_C
#print axioms Main7A2.AuditSpecial.pure_B_equality
#print axioms Main7A2.AuditSpecial.pure_B_unique
#print axioms Main7A2.AuditSpecial.clean_charge_ge_one
#print axioms Main7A2.AuditSpecial.pure_clean_adj_B
#print axioms Main7A2.AuditSpecial.pure_clean_card_le_three
