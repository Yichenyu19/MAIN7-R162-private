import Main7A2.R34CQuarticCGroup

open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Each selected clean donor pays its entire unit within the group
of C centres meeting the same actual cubic x. -/
theorem r34c_small_C_donor_group_payment (hc : SevenCritical G)
    {x y s w : V} (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s = 4) (hsx : s ≠ x)
    (exy : G.Adj x y) (eys : G.Adj y s)
    (eyw : G.Adj y w) (hw : G.degree w = 7) (hL : (lowHits G w).card = 0) :
    (∑ q ∈ (clmzC G).filter (G.Adj x), clmzSend G w q) = 1 := by
  classical
  have hyC : y ∈ clmzC G := (mem_clmzC G y).2
    ⟨hy,x,s,hsx.symm,exy.symm,hx,eys,by omega⟩
  let T := (clmzC G).filter (G.Adj x)
  let Q := (clmzC G).filter (G.Adj w)
  have hQ : Q ⊆ T := by
    intro q hq
    obtain ⟨hqC,ewq⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨hqC,?_⟩
    by_cases he : q = y
    · subst q
      exact exy
    obtain ⟨hq7,t,v,htv,eqt,ht,eqv,hv⟩ := (mem_clmzC G q).1 hqC
    have htx := small_C_competitor_cubic hc hx hy (by omega) (by omega)
      hw hq7 ht hsx.symm (fun h => he h.symm) exy eys eyw ewq eqt
    exact htx ▸ eqt.symm
  have hA := clean_special_no_A hc hw hL (Or.inr hyC) eyw.symm
  have hB := clean_C_no_B hc hw hyC eyw.symm
  have hhit : specialHits G w = Q.card := by simp [specialHits,hA,hB,Q]
  have hpos : 0 < Q.card := card_pos.mpr ⟨y,mem_filter.mpr ⟨hyC,eyw.symm⟩⟩
  have hsum : (∑ q ∈ T, clmzSend G w q) = ∑ q ∈ Q, clmzSend G w q := by
    symm
    apply sum_subset hQ
    intro q hq hnot
    have hqC := (mem_filter.mp hq).1
    have hn : ¬ G.Adj w q := fun e => hnot (mem_filter.mpr ⟨hqC,e⟩)
    simp [clmzSend,hn]
  change (∑ q ∈ T, clmzSend G w q) = 1
  rw [hsum]
  have hrow : ∀ q ∈ Q, clmzSend G w q = 1 / (Q.card : ℚ) := by
    intro q hq
    obtain ⟨hqC,ewq⟩ := mem_filter.mp hq
    simp [clmzSend,hw,hL,hqC,ewq,hhit]
  rw [show (∑ q ∈ Q, clmzSend G w q) = ∑ _q ∈ Q, (1 / (Q.card : ℚ)) from sum_congr rfl hrow]
  rw [sum_const,nsmul_eq_mul]
  have hn : (Q.card : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
  field_simp

/-- In the low-excess region, all C centres spend exactly 3/2:
the two-cubic case has already been excluded. -/
theorem C_total_send_of_low_excess (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y : V} (hyC : y ∈ clmzC G) : (∑ w, clmzSend G y w) = 3/2 := by
  obtain ⟨hy,x,s,hxs,e,hx,f,hs⟩ := (mem_clmzC G y).1 hyC
  have hslo := r33c_C_second_degree_ge_three G hc hx hxs e f
  have hn : G.degree s ≠ 3 := fun h => r34c_no_double_cubic_C G hc hS hx hy h hxs.symm e.symm f
  have h := C_total_send hc e.symm hx hy hslo hs hxs.symm f
  norm_num [hn] at h
  exact h

theorem C_balanced_receipts_lower (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y : V} (hyC : y ∈ clmzC G) (D : Finset V) :
    -(1/2 : ℚ) + ∑ w ∈ D, clmzSend G w y ≤ balancedCharge G y := by
  have hy := ((mem_clmzC G y).1 hyC).1
  have hrecv : (∑ w ∈ D, clmzSend G w y) ≤ ∑ w, clmzSend G w y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => clmzSend_nonneg G w y)
  have hpay : 0 ≤ ∑ w, c5Supplement G w y := sum_nonneg (fun w _ => c5Supplement_nonneg G w y)
  rw [balancedCharge_C G hyC]
  unfold clmzCharge
  rw [hy,C_total_send_of_low_excess hc hS hyC]
  norm_num
  linarith

/-- Group charging excludes every 3--4 special centre at excess at
most two, without unique cubic ownership or clean exclusivity. -/
theorem r34c_no_quartic_C (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y s : V} (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s = 4) (e : G.Adj x y) (f : G.Adj y s) : False := by
  classical
  have hsx : s ≠ x := by intro h; rw [h,hx] at hs; omega
  let T := (clmzC G).filter (G.Adj x)
  have hyC : y ∈ clmzC G := (mem_clmzC G y).2
    ⟨hy,x,s,hsx.symm,e.symm,hx,f,by omega⟩
  have hT : 0 < T.card := card_pos.mpr ⟨y,mem_filter.mpr ⟨hyC,e⟩⟩
  obtain ⟨D,hD,hdata⟩ := small_C_group_donors hc e hx hy hs hsx f
  have hp (w : V) (hw : w ∈ D) : (∑ q ∈ T, clmzSend G w q) = 1 := by
    obtain ⟨ew,hw7,hL⟩ := hdata w hw
    exact r34c_small_C_donor_group_payment hc hx hy hs hsx e f ew hw7 hL
  have hsum : (∑ q ∈ T, (-(1/2 : ℚ) + ∑ w ∈ D, clmzSend G w q)) ≤
      ∑ q ∈ T, balancedCharge G q :=
    sum_le_sum (fun q hq => C_balanced_receipts_lower hc hS (mem_filter.mp hq).1 D)
  rw [sum_add_distrib,sum_comm (s := T) (t := D)] at hsum
  have he : (∑ w ∈ D, ∑ q ∈ T, clmzSend G w q) = (D.card : ℚ) := by
    rw [show (∑ w ∈ D, ∑ q ∈ T, clmzSend G w q) = ∑ _w ∈ D, (1 : ℚ) from sum_congr rfl hp]
    simp
  rw [he,sum_const,nsmul_eq_mul] at hsum
  have hle : (∑ q ∈ T, balancedCharge G q) ≤ ∑ q, balancedCharge G q :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _ => r34c_balanced_nonneg G hc q)
  have ht := r34c_balanced_total_le_two G hS
  have hDq : (2 : ℚ) + (T.card : ℚ) ≤ (D.card : ℚ) := by exact_mod_cast hD
  have hTq : (0 : ℚ) < (T.card : ℚ) := by exact_mod_cast hT
  linarith

/-- Low excess now forces all C centres into the true 3--5 domain. -/
theorem r34c_all_C5 (hc : SevenCritical G) (hS : defectSum G ≤ 2) : AllC5 G := by
  intro y hyC
  obtain ⟨hy,x,s,hxs,e,hx,f,hs⟩ := (mem_clmzC G y).1 hyC
  have hslo := r33c_C_second_degree_ge_three G hc hx hxs e f
  have hn3 : G.degree s ≠ 3 := fun h => r34c_no_double_cubic_C G hc hS hx hy h hxs.symm e.symm f
  have hn4 : G.degree s ≠ 4 := fun h => r34c_no_quartic_C hc hS hx hy h e.symm f
  exact ⟨x,s,hx,by omega,e.symm,f⟩

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r34c_small_C_donor_group_payment
#print axioms Main7A2.AuditSpecial.r34c_no_quartic_C
#print axioms Main7A2.AuditSpecial.r34c_all_C5
