import Main7A2.AuditSpecialFiveExclusion

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Actual clean donors for every C centre with second degree at
most four, with no restriction on degrees elsewhere in the graph. -/
theorem small_special_clean_donors (hc : SevenCritical G)
    {x y s : V} (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s ≤ 4) (hsx : s ≠ x) (eys : G.Adj y s) :
    ∃ D : Finset V, (if G.degree s = 3 then 5 else 3) ≤ D.card ∧
      ∀ w ∈ D, G.Adj y w ∧ G.degree w = 7 ∧ (lowHits G w).card = 0 := by
  classical
  let N := ((G.neighborFinset y).erase x).erase s
  have hxN := (G.mem_neighborFinset y x).2 hxy.symm
  have hsN : s ∈ (G.neighborFinset y).erase x :=
    mem_erase.mpr ⟨hsx,(G.mem_neighborFinset y s).2 eys⟩
  have hN : N.card = 5 := by
    dsimp [N]
    rw [card_erase_of_mem hsN,card_erase_of_mem hxN,SimpleGraph.card_neighborFinset_eq_degree,hy]
  have data (w : V) (hw : w ∈ N) : w ≠ s ∧ w ≠ x ∧ G.Adj y w := by
    obtain ⟨hws,hw'⟩ := mem_erase.mp hw
    obtain ⟨hwx,hw''⟩ := mem_erase.mp hw'
    exact ⟨hws,hwx,(G.mem_neighborFinset y w).1 hw''⟩
  let F := (G.neighborFinset y).filter (fun w => G.degree w = 7 ∧ w ≠ x)
  have hF : 5 ≤ F.card := by
    have h := hc.vizing_adjacency hxy.symm
    change 8 ≤ G.degree x + F.card at h
    omega
  have hsub : F ⊆ N := by
    intro w hw
    obtain ⟨hwN,hw7,hwx⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨fun h => by rw [h] at hw7; omega,mem_erase.mpr ⟨hwx,hwN⟩⟩
  have hFN : F = N := eq_of_subset_of_card_le hsub (by omega)
  let D := N.filter (fun w => ¬ G.Adj x w)
  let S := N.filter (G.Adj x)
  have hS : S.card ≤ 2 := by
    have hsub : S ⊆ (G.neighborFinset x).erase y := by
      intro w hw
      obtain ⟨hwN,hwx⟩ := mem_filter.mp hw
      exact mem_erase.mpr ⟨(data w hwN).2.2.ne.symm,(G.mem_neighborFinset x w).2 hwx⟩
    have h := card_le_card hsub
    rw [card_erase_of_mem ((G.mem_neighborFinset x y).2 hxy),
      SimpleGraph.card_neighborFinset_eq_degree,hx] at h
    omega
  have hpart := card_filter_add_card_filter_not (s := N) (G.Adj x)
  change S.card + D.card = N.card at hpart
  have hD : (if G.degree s = 3 then 5 else 3) ≤ D.card := by
    by_cases hs3 : G.degree s = 3
    · rw [if_pos hs3]
      have he : S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨hwN,exw⟩ := mem_filter.mp hw
        obtain ⟨hws,hwx,eyw⟩ := data w hwN
        obtain ⟨_,hno⟩ := double_cubic_neighbour_clean hc hxy hx hy hs3 hsx eys eyw hwx hws
        exact hno x exw.symm hx
      rw [he,card_empty] at hpart
      omega
    · rw [if_neg hs3]
      omega
  refine ⟨D,hD,?_⟩
  intro w hw
  obtain ⟨hwN,hnx⟩ := mem_filter.mp hw
  obtain ⟨hws,hwx,eyw⟩ := data w hwN
  have hwF : w ∈ F := hFN.symm ▸ hwN
  have hw7 := (mem_filter.mp hwF).2.1
  refine ⟨eyw,hw7,card_eq_zero.mpr ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨ewz,hzle⟩ := (mem_lowHits G w z).1 hz
  have hxz : x ≠ z := by intro h; subst z; exact hnx ewz.symm
  have hyz : y ≠ z := by intro h; subst z; omega
  exact special_no_remote_le_five hc hxy hx hy hs hsx hzle hwx.symm hxz hyz hws
    eys eyw ewz.symm

/-- Two different low neighbours at this C centre are its exact
physical low set, directly from VAL. -/
theorem special_lowHits_pair (hc : SevenCritical G) {x y s : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s ≤ 5) (hsx : s ≠ x) (eys : G.Adj y s) :
    lowHits G y = {x,s} := by
  classical
  have hcap := full_lowHits_bound G hc hy hxy.symm
  have hsub : ({x,s} : Finset V) ⊆ lowHits G y := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with h | h
    · subst w
      exact (mem_lowHits G y x).2 ⟨hxy.symm,by omega⟩
    · subst w
      exact (mem_lowHits G y s).2 ⟨eys,hs⟩
  symm
  apply eq_of_subset_of_card_le hsub
  rw [card_pair hsx.symm]
  omega

/-- The real CLMZ charge of a C centre with second degree three or
four exceeds two, conditional only on clean donor exclusivity.
No other graph degree-domain hypothesis is used. -/
theorem small_special_charge_gt_two (hc : SevenCritical G)
    (hex : PureCleanExclusive G)
    {x y s : V} (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s = 3 ∨ G.degree s = 4) (hsx : s ≠ x) (eys : G.Adj y s) :
    2 < clmzCharge G y := by
  classical
  have hsle : G.degree s ≤ 4 := by omega
  have hC : y ∈ clmzC G := (mem_clmzC G y).2 ⟨hy,x,s,hsx.symm,hxy.symm,hx,eys,by omega⟩
  have hpair := special_lowHits_pair hc hxy hx hy (by omega) hsx eys
  have hcard : (lowHits G y).card = 2 := by rw [hpair,card_pair hsx.symm]
  obtain ⟨D,hD,hdata⟩ := small_special_clean_donors hc hxy hx hy hsle hsx eys
  have hr : (D.card : ℚ) ≤ ∑ w, clmzSend G w y := by
    calc
      _ = ∑ w ∈ D, clmzSend G w y := by
        rw [show (∑ w ∈ D, clmzSend G w y) = ∑ _w ∈ D, (1 : ℚ) from by
          apply sum_congr rfl
          intro w hw
          obtain ⟨ew,hw7,hL⟩ := hdata w hw
          exact pure_clean_send_one hex hw7 hL ew.symm (.inr hC)]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun w _ _ => clmzSend_nonneg G w y)
  have hsend (w : V) : clmzSend G y w =
      if w = x then 1 else if w = s then (if G.degree s = 3 then 1 else 1/2) else 0 := by
    by_cases hwx : w = x
    · subst w
      simp [clmzSend,hxy.symm,hy,hx,hcard]
    · by_cases hws : w = s
      · subst w
        rcases hs with h3 | h4
        · simp [clmzSend,eys,hy,hcard,hwx,h3]
        · simp [clmzSend,eys,hy,hcard,hwx,h4]
      · by_cases e : G.Adj y w
        · have hn : w ∉ lowHits G y := by simp [hpair,hwx,hws]
          have hgt : 5 < G.degree w := by
            by_contra h
            exact hn ((mem_lowHits G y w).2 ⟨e,by omega⟩)
          have h2 : G.degree w ≠ 2 := by omega
          have h3 : G.degree w ≠ 3 := by omega
          have h4 : G.degree w ≠ 4 := by omega
          have h5 : G.degree w ≠ 5 := by omega
          simp [clmzSend,e,hy,hcard,hwx,hws,h2,h3,h4,h5]
        · simp [clmzSend,e,hwx,hws]
  have hout : (∑ w, clmzSend G y w) = 1 + (if G.degree s = 3 then (1 : ℚ) else 1/2) := by
    simp_rw [hsend]
    have hsplit (w : V) :
        (if w = x then (1 : ℚ) else if w = s then (if G.degree s = 3 then 1 else 1/2) else 0) =
        (if w = x then (1 : ℚ) else 0) +
          (if w = s then (if G.degree s = 3 then 1 else 1/2) else 0) := by
      by_cases h : w = x
      · subst w
        simp [hsx.symm]
      · simp [h]
    simp_rw [hsplit]
    rw [sum_add_distrib]
    simp
  unfold clmzCharge
  rw [hy,hout]
  rcases hs with h3 | h4
  · rw [if_pos h3] at hD ⊢
    have hq : (5 : ℚ) ≤ (D.card : ℚ) := by exact_mod_cast hD
    norm_num
    linarith
  · have hn : G.degree s ≠ 3 := by omega
    rw [if_neg hn] at hD ⊢
    have hq : (3 : ℚ) ≤ (D.card : ℚ) := by exact_mod_cast hD
    norm_num
    linarith

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.small_special_clean_donors
#print axioms Main7A2.AuditSpecial.special_lowHits_pair
#print axioms Main7A2.AuditSpecial.small_special_charge_gt_two
