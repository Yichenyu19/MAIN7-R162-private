import Main7A2.AuditSpecialSmallCharge

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In a true 3--6 root, every neighbour other than the cubic is
full; any such neighbour avoiding the cubic is genuinely clean. -/
theorem B_other_neighbour_clean (hc : SevenCritical G)
    {x y w : V} (hxy : G.Adj x y) (hx : G.degree x = 3)
    (hy : G.degree y = 6) (eyw : G.Adj y w) (hwx : w ≠ x)
    (hnx : ¬ G.Adj x w) :
    G.degree w = 7 ∧ (lowHits G w).card = 0 := by
  classical
  let N := (G.neighborFinset y).erase x
  let F := (G.neighborFinset y).filter (fun v => G.degree v = 7 ∧ v ≠ x)
  have hN : N.card = 5 := by
    dsimp [N]
    rw [card_erase_of_mem ((G.mem_neighborFinset y x).2 hxy.symm),
      SimpleGraph.card_neighborFinset_eq_degree,hy]
  have hF : 5 ≤ F.card := by
    have h := hc.vizing_adjacency hxy.symm
    change 8 ≤ G.degree x + F.card at h
    omega
  have hsub : F ⊆ N := by
    intro v hv
    obtain ⟨ha,_,hn⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨hn,ha⟩
  have hFN : F = N := eq_of_subset_of_card_le hsub (by omega)
  have hwN : w ∈ N := mem_erase.mpr ⟨hwx,(G.mem_neighborFinset y w).2 eyw⟩
  have hwF : w ∈ F := hFN.symm ▸ hwN
  have hw7 := (mem_filter.mp hwF).2.1
  refine ⟨hw7,card_eq_zero.mpr ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨ewz,hzle⟩ := (mem_lowHits G w z).1 hz
  have hxz : x ≠ z := by intro h; subst z; exact hnx ewz.symm
  have hyz : y ≠ z := by intro h; subst z; omega
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour hxy
  have hf := tight_path_full_of_second_nonfull hc.no_seven_colour hxy
    (by omega) (by omega) hwx.symm hxz hyz eyw ewz.symm φ
  omega

theorem B_three_real_clean (hc : SevenCritical G)
    {x y : V} (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 6) :
    ∃ D : Finset V, 3 ≤ D.card ∧
      ∀ w ∈ D, G.Adj y w ∧ G.degree w = 7 ∧ (lowHits G w).card = 0 := by
  classical
  let N := (G.neighborFinset y).erase x
  let S := N.filter (G.Adj x)
  let D := N.filter (fun w => ¬ G.Adj x w)
  have hN : N.card = 5 := by
    dsimp [N]
    rw [card_erase_of_mem ((G.mem_neighborFinset y x).2 hxy.symm),
      SimpleGraph.card_neighborFinset_eq_degree,hy]
  have hS : S.card ≤ 2 := by
    have hsub : S ⊆ (G.neighborFinset x).erase y := by
      intro w hw
      obtain ⟨hwN,exw⟩ := mem_filter.mp hw
      obtain ⟨_,hwn⟩ := mem_erase.mp hwN
      have eyw := (G.mem_neighborFinset y w).1 hwn
      exact mem_erase.mpr ⟨eyw.ne.symm,(G.mem_neighborFinset x w).2 exw⟩
    have h := card_le_card hsub
    rw [card_erase_of_mem ((G.mem_neighborFinset x y).2 hxy),
      SimpleGraph.card_neighborFinset_eq_degree,hx] at h
    omega
  have hp := card_filter_add_card_filter_not (s := N) (G.Adj x)
  change S.card + D.card = N.card at hp
  refine ⟨D,by omega,?_⟩
  intro w hw
  obtain ⟨hwN,hnx⟩ := mem_filter.mp hw
  obtain ⟨hwx,hwn⟩ := mem_erase.mp hwN
  have eyw := (G.mem_neighborFinset y w).1 hwn
  exact ⟨eyw,B_other_neighbour_clean hc hxy hx hy eyw hwx hnx⟩

/-- A clean physical vertex cannot share two B centres. -/
theorem clean_B_unique (hc : SevenCritical G) {w y q : V}
    (hw : G.degree w = 7) (hL : (lowHits G w).card = 0)
    (hyB : y ∈ clmzB G) (hqB : q ∈ clmzB G)
    (ewy : G.Adj w y) (ewq : G.Adj w q) : q = y := by
  by_contra hn
  obtain ⟨hy,x,eyx,hx⟩ := (mem_clmzB G y).1 hyB
  have hq := ((mem_clmzB G q).1 hqB).1
  have hq7 := B_clean_donor_other_full hc hx hy eyx.symm hw hL ewy.symm ewq hn
  omega

theorem clean_B_hits_le_one (hc : SevenCritical G) {w : V}
    (hw : G.degree w = 7) (hL : (lowHits G w).card = 0) :
    ((clmzB G).filter (G.Adj w)).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro y hy q hq
  obtain ⟨hyB,ey⟩ := mem_filter.mp hy
  obtain ⟨hqB,eq⟩ := mem_filter.mp hq
  exact (clean_B_unique hc hw hL hyB hqB ey eq).symm

/-- In the absence of A and C, the actual clean-donor uniqueness
contract is now a theorem, without an assumption on the other degrees. -/
theorem clean_exclusive_of_no_A_C (hc : SevenCritical G)
    (hA : parentSet G = ∅) (hC : clmzC G = ∅) :
    PureCleanExclusive G := by
  classical
  intro w hw hL
  have h := clean_B_hits_le_one hc hw hL
  unfold specialHits
  rw [allParentHits_eq_filter,hA,hC]
  simpa using h

/-- The B lower bound no longer assumes a pure 3/6/7 degree domain. -/
theorem B_charge_ge_two_general (hc : SevenCritical G)
    (hex : PureCleanExclusive G) {y : V} (hyB : y ∈ clmzB G) :
    2 ≤ clmzCharge G y := by
  classical
  obtain ⟨hy,x,eyx,hx⟩ := (mem_clmzB G y).1 hyB
  obtain ⟨D,hD,hdata⟩ := B_three_real_clean hc eyx.symm hx hy
  let N := (G.neighborFinset y).erase x
  let F := (G.neighborFinset y).filter (fun w => G.degree w = 7 ∧ w ≠ x)
  have hN : N.card = 5 := by
    dsimp [N]
    rw [card_erase_of_mem ((G.mem_neighborFinset y x).2 eyx),
      SimpleGraph.card_neighborFinset_eq_degree,hy]
  have hF : 5 ≤ F.card := by
    have h := hc.vizing_adjacency eyx
    change 8 ≤ G.degree x + F.card at h
    omega
  have hsub : F ⊆ N := by
    intro w hw
    obtain ⟨ha,_,hn⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨hn,ha⟩
  have hFN : F = N := eq_of_subset_of_card_le hsub (by omega)
  have hsend (w : V) : clmzSend G y w = if w = x then 1 else 0 := by
    by_cases he : w = x
    · subst w
      simp [clmzSend,eyx,hy,hx]
    · by_cases e : G.Adj y w
      · have hm : w ∈ N := mem_erase.mpr ⟨he,(G.mem_neighborFinset y w).2 e⟩
        have hm' : w ∈ F := hFN.symm ▸ hm
        have h7 := (mem_filter.mp hm').2.1
        simp [clmzSend,e,hy,h7,he]
      · simp [clmzSend,e,he]
  have htotal : (∑ w, clmzSend G y w) = 1 := by
    simp_rw [hsend]
    simp
  have hr : (D.card : ℚ) ≤ ∑ w, clmzSend G w y := by
    calc
      _ = ∑ w ∈ D, clmzSend G w y := by
        rw [show (∑ w ∈ D, clmzSend G w y) = ∑ _w ∈ D, (1 : ℚ) from by
          apply sum_congr rfl
          intro w hw
          obtain ⟨e,hw7,hL⟩ := hdata w hw
          exact pure_clean_send_one hex hw7 hL e.symm (.inl hyB)]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun w _ _ => clmzSend_nonneg G w y)
  have hq : (3 : ℚ) ≤ (D.card : ℚ) := by exact_mod_cast hD
  unfold clmzCharge
  rw [hy,htotal]
  norm_num
  linarith

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.B_other_neighbour_clean
#print axioms Main7A2.AuditSpecial.B_three_real_clean
#print axioms Main7A2.AuditSpecial.clean_B_unique
#print axioms Main7A2.AuditSpecial.clean_B_hits_le_one
#print axioms Main7A2.AuditSpecial.clean_exclusive_of_no_A_C
#print axioms Main7A2.AuditSpecial.B_charge_ge_two_general
