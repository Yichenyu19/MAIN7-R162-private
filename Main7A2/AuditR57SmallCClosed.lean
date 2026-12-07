import Main7A2.AuditR57SmallCCount
open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A clean donor of a small C centre spends its whole unit
within the actual C neighbours of the same cubic. -/
theorem small_C_donor_group_payment (hc : SevenCritical G)
    {x y s w : V} (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s = 4) (hw : G.degree w = 7)
    (hL : (lowHits G w).card = 0)
    (e : G.Adj x y) (f : G.Adj y s) (g : G.Adj w y) :
    (∑ q ∈ (G.neighborFinset x).filter (fun q => q ∈ clmzC G), clmzSend G w q) = 1 := by
  classical
  have hxs : x ≠ s := by intro h; rw [h,hs] at hx; omega
  have hyC : y ∈ clmzC G := (mem_clmzC G y).2 ⟨hy,x,s,hxs,e.symm,hx,f,by omega⟩
  let T := (G.neighborFinset x).filter (fun q => q ∈ clmzC G)
  let K := (clmzC G).filter (G.Adj w)
  have hKT : K ⊆ T := by
    intro q hq
    obtain ⟨hqC,ewq⟩ := mem_filter.mp hq
    by_cases he : q = y
    · subst q
      exact mem_filter.mpr ⟨(G.mem_neighborFinset x y).2 e,hyC⟩
    obtain ⟨hq7,t,z,_,eqt,ht,_,_⟩ := (mem_clmzC G q).1 hqC
    have htx := small_C_competitor_cubic hc hx hy (by omega) (by omega)
      hw hq7 ht hxs (Ne.symm he) e f g.symm ewq eqt
    exact mem_filter.mpr ⟨(G.mem_neighborFinset x q).2 (htx ▸ eqt.symm),hqC⟩
  have hA := clean_special_no_A hc hw hL (.inr hyC) g
  have hB := clean_C_no_B hc hw hyC g
  have hhit : specialHits G w = K.card := by simp [specialHits,hA,hB,K]
  have hpos : K.card ≠ 0 := card_ne_zero.mpr ⟨y,mem_filter.mpr ⟨hyC,g⟩⟩
  change (∑ q ∈ T, clmzSend G w q) = 1
  rw [← sum_subset hKT (fun q hq hn => by
    have hqC := (mem_filter.mp hq).2
    have hn' : ¬ G.Adj w q := fun he => hn (mem_filter.mpr ⟨hqC,he⟩)
    simp [clmzSend,hn'])]
  have hsends : ∀ q ∈ K, clmzSend G w q = 1 / (K.card : ℚ) := by
    intro q hq
    obtain ⟨hqC,he⟩ := mem_filter.mp hq
    simp [clmzSend,hw,hL,hqC,he,hhit]
  rw [sum_congr rfl hsends]
  simp only [sum_const,nsmul_eq_mul]
  have hq : (K.card : ℚ) ≠ 0 := by exact_mod_cast hpos
  field_simp

/-- The entire group of C neighbours of a cubic pays at most
one half of its initial unit at each centre, once double cubics
have been excluded. -/
theorem C_group_charge_lower (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x q : V} (hx : G.degree x = 3)
    (eq : G.Adj x q) (hqC : q ∈ clmzC G) (D : Finset V) :
    -(1/2 : ℚ) + (∑ w ∈ D, clmzSend G w q) ≤ balancedCharge G q := by
  classical
  obtain ⟨hq,t,s,hts,eqt,ht,eqs,hs⟩ := (mem_clmzC G q).1 hqC
  have hpair := special_lowHits_pair hc eqt.symm ht hq hs hts.symm eqs
  have hm := (mem_lowHits G q x).2 ⟨eq.symm,by omega⟩
  rw [hpair,mem_insert,mem_singleton] at hm
  have hxs : x = t := by
    rcases hm with h | h
    · exact h
    · subst s
      exact False.elim (C_no_double_cubic_low_excess hc hS ht hx hq hts.symm eqt.symm eqs)
  subst t
  have hslo := r33c_C_second_degree_ge_three G hc ht hts eqt eqs
  have hsn : G.degree s ≠ 3 := fun h =>
    C_no_double_cubic_low_excess hc hS ht h hq hts.symm eqt.symm eqs
  have hout := C_total_send hc eqt.symm ht hq hslo hs hts.symm eqs
  rw [ite_eq_right hsn] at hout
  have hin : (∑ w ∈ D, clmzSend G w q) ≤ ∑ w, clmzSend G w q :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => clmzSend_nonneg G w q)
  have hp : 0 ≤ ∑ w, c5Supplement G w q :=
    sum_nonneg (fun w _ => c5Supplement_nonneg G w q)
  rw [balancedCharge_C G hqC]
  unfold clmzCharge
  rw [hq,hout]
  norm_num
  linarith

/-- Small C with a quartic endpoint is impossible at excess at
most two: count the entire physical cubic-owner group jointly. -/
theorem C_no_quartic_low_excess (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y s : V} (hx : G.degree x = 3) (hs : G.degree s = 4) (hy : G.degree y = 7)
    (e : G.Adj x y) (f : G.Adj y s) : False := by
  classical
  have hxs : x ≠ s := by intro h; rw [h,hs] at hx; omega
  have hyC : y ∈ clmzC G := (mem_clmzC G y).2 ⟨hy,x,s,hxs,e.symm,hx,f,by omega⟩
  let T := (G.neighborFinset x).filter (fun q => q ∈ clmzC G)
  let D := (ActualClean G).filter (G.Adj y)
  have hD : T.card + 2 ≤ D.card := small_C_clean_ge_multiplicity hc e hx hyC hs f
  have hT : 0 < T.card := card_pos.mpr ⟨y,mem_filter.mpr ⟨(G.mem_neighborFinset x y).2 e,hyC⟩⟩
  have hsum := sum_le_sum (s := T) (fun q hq => by
    obtain ⟨hqx,hqC⟩ := mem_filter.mp hq
    exact C_group_charge_lower hc hS hx ((G.mem_neighborFinset x q).1 hqx) hqC D)
  rw [sum_add_distrib, sum_comm (s := T) (t := D)] at hsum
  have he : ∀ w ∈ D, (∑ q ∈ T, clmzSend G w q) = 1 := by
    intro w hw
    obtain ⟨hZ,eyw⟩ := mem_filter.mp hw
    obtain ⟨_,hw7,hL⟩ := mem_filter.mp hZ
    exact small_C_donor_group_payment hc hx hy hs hw7 hL e f eyw.symm
  rw [sum_congr rfl he] at hsum
  simp only [sum_const,nsmul_eq_mul,mul_one] at hsum
  have hle := balanced_subset_le_two hc hS T
  have hDq : (T.card : ℚ) + 2 ≤ D.card := by exact_mod_cast hD
  have hTq : (0 : ℚ) < T.card := by exact_mod_cast hT
  linarith

theorem all_C5_low_excess (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    AllC5 G := by
  intro y hy
  obtain ⟨hy7,x,s,hxs,e,hx,f,hs⟩ := (mem_clmzC G y).1 hy
  have hlo := r33c_C_second_degree_ge_three G hc hx hxs e f
  have hs3 : G.degree s ≠ 3 := fun h =>
    C_no_double_cubic_low_excess hc hS hx h hy7 hxs.symm e.symm f
  have hs4 : G.degree s ≠ 4 := fun h =>
    C_no_quartic_low_excess hc hS hx h hy7 e.symm f
  exact ⟨x,s,hx,by omega,e.symm,f⟩

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.small_C_donor_group_payment
#print axioms Main7A2.AuditSpecial.C_group_charge_lower
#print axioms Main7A2.AuditSpecial.C_no_quartic_low_excess
#print axioms Main7A2.AuditSpecial.all_C5_low_excess
