import Main7A2.AuditR57BEquality
open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem B_total_send_one (hc : SevenCritical G)
    {y : V} (hyB : y ∈ clmzB G) :
    (∑ w, clmzSend G y w) = 1 := by
  classical
  obtain ⟨hy,x,eyx,hx⟩ := (mem_clmzB G y).1 hyB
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
  exact htotal

theorem B_equality_clean_card (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y : V} (hy : y ∈ clmzB G) : (ActualClean G).card = 3 := by
  classical
  obtain ⟨hy6,x,eyx,hx⟩ := (mem_clmzB G y).1 hy
  obtain ⟨D,hD,hdata⟩ := B_three_real_clean hc eyx.symm hx hy6
  have hsub : D ⊆ ActualClean G := by
    intro w hw
    obtain ⟨_,hw7,hL⟩ := hdata w hw
    exact mem_filter.mpr ⟨mem_univ _,hw7,hL⟩
  have hlow := card_le_card hsub
  have hrecv : ((ActualClean G).card : ℚ) ≤ ∑ w, clmzSend G w y := by
    calc
      _ = ∑ w ∈ ActualClean G, clmzSend G w y := by
        have he : ∀ w ∈ ActualClean G, clmzSend G w y = 1 := by
          intro w hw
          obtain ⟨_,hw7,hL⟩ := mem_filter.mp hw
          have e := B_equality_clean_adj hc hS hy hw
          have hone := clean_B_local_one hc hw7 hL hy e
          simp [clmzSend,e,hw7,hL,hone,hy]
        rw [sum_congr rfl he]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun w _ _ => clmzSend_nonneg G w y)
  have heq := (B_low_excess_equality hc hS hy).1
  rw [B_balanced_eq_original hy] at heq
  unfold clmzCharge at heq
  rw [hy6,B_total_send_one hc hy] at heq
  norm_num at heq
  have hu : ((ActualClean G).card : ℚ) ≤ 3 := by linarith
  have hu' : (ActualClean G).card ≤ 3 := by exact_mod_cast hu
  omega

theorem B_equality_remote_low_five (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y w q : V} (hx : G.degree x = 3) (hy : G.degree y = 6)
    (exy : G.Adj x y) (hw : w ∈ ActualClean G)
    (eyw : G.Adj y w) (ewq : G.Adj w q)
    (hnx : ¬ G.Adj x q) (hnZ : q ∉ ActualClean G) :
    G.degree q = 7 ∧ 2 ≤ (lowHits G q).card ∧
      (∀ t ∈ lowHits G q, G.degree t = 5) := by
  classical
  obtain ⟨_,hw7,hL⟩ := mem_filter.mp hw
  have hqy : q ≠ y := fun h => hnx (h.symm ▸ exy)
  have hq := B_clean_donor_other_full hc hx hy exy hw7 hL eyw ewq hqy
  have hxw : x ≠ w := by intro h; rw [h,hw7] at hx; omega
  have hxq : x ≠ q := by intro h; rw [h,hq] at hx; omega
  have hdata : ∀ t ∈ lowHits G q, G.degree t = 5 := by
    intro t ht
    obtain ⟨eqt,htle⟩ := (mem_lowHits G q t).1 ht
    have htx : t ≠ x := by intro h; subst t; exact hnx eqt.symm
    have hty : t ≠ y := by intro h; rw [h,hy] at htle; omega
    have htw : t ≠ w := by intro h; rw [h,hw7] at htle; omega
    have hbound := critical_tight_five_path_degree_ge hc exy (by omega) (by omega)
      eyw ewq eqt hxw hxq htx.symm hqy.symm hty.symm htw.symm
    omega
  have hpos : 0 < (lowHits G q).card := by
    by_contra h
    exact hnZ (mem_filter.mpr ⟨mem_univ _,hq,by omega⟩)
  have hB : y ∈ clmzB G := (mem_clmzB G y).2 ⟨hy,x,exy.symm,hx⟩
  have hP := (B_equality_no_C_or_P hc hS hB).2
  refine ⟨hq,?_,hdata⟩
  by_contra h
  obtain ⟨t,ht⟩ := card_pos.mp hpos
  have hL' : lowHits G q = {t} := by
    ext v
    rw [mem_singleton]
    constructor
    · intro hv
      exact card_le_one.mp (by omega : (lowHits G q).card ≤ 1) v hv t ht
    · rintro rfl
      exact ht
  have hmem : q ∈ ActualFiveReceivers G :=
    mem_filter.mpr ⟨mem_univ _,hq,t,hdata t ht,hL'⟩
  rw [hP] at hmem
  simp at hmem

theorem B_equality_two_remote_five_supports (hc : SevenCritical G)
    (hS : defectSum G ≤ 2)
    {x y w : V} (hx : G.degree x = 3) (hy : G.degree y = 6)
    (exy : G.Adj x y) (hw : w ∈ ActualClean G) :
    ∃ Q : Finset V, 2 ≤ Q.card ∧ ∀ q ∈ Q, G.Adj w q ∧ G.degree q = 7 ∧
      2 ≤ (lowHits G q).card ∧ (∀ t ∈ lowHits G q, G.degree t = 5) := by
  classical
  have hB : y ∈ clmzB G := (mem_clmzB G y).2 ⟨hy,x,exy.symm,hx⟩
  have ewy := B_equality_clean_adj hc hS hB hw
  have hw7 := (mem_filter.mp hw).2.1
  have hZ := B_equality_clean_card hc hS hB
  let A := G.neighborFinset x ∪ (ActualClean G).erase w
  let Q := G.neighborFinset w \ A
  have hA : A.card ≤ 5 := by
    have h := card_union_le (G.neighborFinset x) ((ActualClean G).erase w)
    rw [SimpleGraph.card_neighborFinset_eq_degree,hx,card_erase_of_mem hw,hZ] at h
    omega
  have hN : (G.neighborFinset w).card = 7 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree,hw7]
  have hcover : G.neighborFinset w ⊆ Q ∪ A := by
    intro q hq
    by_cases h : q ∈ A
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hq,h⟩)
  have h1 := card_le_card hcover
  have h2 := card_union_le Q A
  refine ⟨Q,by omega,?_⟩
  intro q hq
  obtain ⟨hqN,hnA⟩ := mem_sdiff.mp hq
  have ewq := (G.mem_neighborFinset w q).1 hqN
  have hnx : ¬ G.Adj x q := fun h => hnA (mem_union_left _ ((G.mem_neighborFinset x q).2 h))
  have hnZ : q ∉ ActualClean G := fun h =>
    hnA (mem_union_right _ (mem_erase.mpr ⟨ewq.ne.symm,h⟩))
  exact ⟨ewq,B_equality_remote_low_five hc hS hx hy exy hw ewy.symm ewq hnx hnZ⟩

theorem B_impossible_of_no_five (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hn5 : ∀ v, G.degree v ≠ 5) : clmzB G = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hy6,x,e,hx⟩ := (mem_clmzB G y).1 hy
  have hZ := B_equality_clean_card hc hS hy
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (ActualClean G).card by omega)
  obtain ⟨Q,hQ,hdata⟩ := B_equality_two_remote_five_supports hc hS hx hy6 e.symm hw
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < Q.card by omega)
  obtain ⟨_,_,hL,hfive⟩ := hdata q hq
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (lowHits G q).card by omega)
  exact hn5 t (hfive t ht)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.B_total_send_one
#print axioms Main7A2.AuditSpecial.B_equality_clean_card
#print axioms Main7A2.AuditSpecial.B_equality_remote_low_five
#print axioms Main7A2.AuditSpecial.B_equality_two_remote_five_supports
#print axioms Main7A2.AuditSpecial.B_impossible_of_no_five
