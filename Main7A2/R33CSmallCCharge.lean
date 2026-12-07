import Main7A2.R33CSmallCCompetition
import Main7A2.AuditC5AggregateCharge

open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The actual clean support pays the reciprocal of the C incidence
count. A and B have already been excluded. -/
theorem clean_C_send_bound (hc : SevenCritical G) {w y : V}
    (hw : G.degree w = 7) (hL : (lowHits G w).card = 0)
    (hy : y ∈ clmzC G) (e : G.Adj w y) {n : ℕ}
    (hn : specialHits G w ≤ n) (hnpos : 0 < n) :
    (1 : ℚ) / n ≤ clmzSend G w y := by
  classical
  have hm : y ∈ (clmzC G).filter (G.Adj w) := mem_filter.mpr ⟨hy,e⟩
  have hpos : 0 < specialHits G w := by
    have hp := card_pos.mpr (show ((clmzC G).filter (G.Adj w)).Nonempty from ⟨y,hm⟩)
    unfold specialHits
    omega
  have hq : (0 : ℚ) < (specialHits G w : ℚ) := by exact_mod_cast hpos
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hnpos
  have hle : (specialHits G w : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hs : clmzSend G w y = 1 / (specialHits G w : ℚ) := by
    simp [clmzSend,hw,hL,hy,e]
  rw [hs]
  exact (div_le_div_iff_of_pos_left (by norm_num : (0 : ℚ) < 1) hnq hq).2 hle

theorem clean_C_hit_cap_seven (hc : SevenCritical G)
    {w y : V} (hw : G.degree w = 7) (hL : (lowHits G w).card = 0)
    (hy : y ∈ clmzC G) (e : G.Adj w y) : specialHits G w ≤ 7 := by
  classical
  have hA := clean_special_no_A hc hw hL (Or.inr hy) e
  have hB := clean_C_no_B hc hw hy e
  have hsub : (clmzC G).filter (G.Adj w) ⊆ G.neighborFinset w := by
    intro q hq
    exact (G.mem_neighborFinset w q).2 (mem_filter.mp hq).2
  have h := card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree,hw] at h
  simpa [specialHits,hA,hB] using h

/-- Uniform exact outgoing charge when the second low endpoint has
degree three, four or five. -/
theorem C_total_send (hc : SevenCritical G) {x y s : V}
    (e : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hslo : 3 ≤ G.degree s) (hshi : G.degree s ≤ 5) (hne : s ≠ x)
    (f : G.Adj y s) :
    (∑ w, clmzSend G y w) = 1 + (if G.degree s = 3 then 1 else 1/2) := by
  classical
  have hp := special_lowHits_pair hc e hx hy hshi hne f
  have hcard : (lowHits G y).card = 2 := by rw [hp,card_pair hne.symm]
  have hsend (w : V) : clmzSend G y w =
      (if w = x then (1 : ℚ) else 0) +
      (if w = s then (if G.degree s = 3 then 1 else 1/2) else 0) := by
    by_cases hwx : w = x
    · subst w
      simp [clmzSend,e.symm,hy,hx,hcard,hne.symm]
    · by_cases hws : w = s
      · subst w
        have hcases : G.degree s = 3 ∨ G.degree s = 4 ∨ G.degree s = 5 := by omega
        rcases hcases with h | h | h <;> norm_num [clmzSend,f,hy,h,hcard,hwx]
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
  simp

/-- General actual donor sum, with one common positive denominator
bound on the selected physical supports. -/
theorem C_receipts_of_cap (hc : SevenCritical G) {y : V}
    (hy : y ∈ clmzC G) (D : Finset V) (n : ℕ) (hn : 0 < n)
    (hD : ∀ w ∈ D, G.Adj y w ∧ G.degree w = 7 ∧
      (lowHits G w).card = 0 ∧ specialHits G w ≤ n) :
    (D.card : ℚ) / n ≤ ∑ w, clmzSend G w y := by
  classical
  calc
    _ = ∑ _w ∈ D, ((1 : ℚ) / n) := by simp [div_eq_mul_inv,nsmul_eq_mul]
    _ ≤ ∑ w ∈ D, clmzSend G w y := by
      apply sum_le_sum
      intro w hw
      obtain ⟨e,hw7,hL,hcap⟩ := hD w hw
      exact clean_C_send_bound hc hw7 hL hy e.symm hcap hn
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun w _ _ => clmzSend_nonneg G w y)

theorem r33c_small_C_charge (hc : SevenCritical G)
    {x y s : V} (e : G.Adj x y) (hx : G.degree x = 3)
    (hy : G.degree y = 7) (hslo : 3 ≤ G.degree s)
    (hshi : G.degree s ≤ 4) (hne : s ≠ x) (f : G.Adj y s) :
    (if G.degree s = 3 then (4 : ℚ) else 1/2) ≤ clmzCharge G y := by
  classical
  have hC : y ∈ clmzC G := (mem_clmzC G y).2
    ⟨hy,x,s,hne.symm,e.symm,hx,f,by omega⟩
  obtain ⟨D,hD,hdata⟩ := small_special_clean_donors hc e hx hy hshi hne f
  have hout := C_total_send hc e hx hy hslo (by omega) hne f
  by_cases hs : G.degree s = 3
  · rw [if_pos hs] at hD hout ⊢
    have hrecv := C_receipts_of_cap hc hC D 1 (by decide) (fun w hw => by
      obtain ⟨ew,hw7,hL⟩ := hdata w hw
      have hcap := small_C_support_cap hc hx hy hslo hshi hw7 hL hne.symm e f ew
      rw [if_pos hs] at hcap
      exact ⟨ew,hw7,hL,hcap⟩)
    have hq : (5 : ℚ) ≤ (D.card : ℚ) := by exact_mod_cast hD
    unfold clmzCharge
    rw [hy,hout]
    norm_num at hrecv ⊢
    linarith
  · rw [if_neg hs] at hD hout ⊢
    have hrecv := C_receipts_of_cap hc hC D 3 (by decide) (fun w hw => by
      obtain ⟨ew,hw7,hL⟩ := hdata w hw
      have hcap := small_C_support_cap hc hx hy hslo hshi hw7 hL hne.symm e f ew
      rw [if_neg hs] at hcap
      exact ⟨ew,hw7,hL,hcap⟩)
    have hq : (3 : ℚ) ≤ (D.card : ℚ) := by exact_mod_cast hD
    unfold clmzCharge
    rw [hy,hout]
    norm_num at hrecv ⊢
    linarith

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r33c_small_C_charge
