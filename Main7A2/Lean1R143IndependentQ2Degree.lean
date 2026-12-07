import Main7A2.Lean1R143NoDoubleSixTriple
import Main7A2.AuditR68OrdinaryFiveMargin
import Main7A2.AuditFiveExactCapacity

open Finset Main7
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000

namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In a q=2 three-owner profile, the two triple supports exclude
both the triple-six and double-six local types. The owner is
single-six or all-high. -/
theorem q2_owner_full_degree
    (hc : SevenCritical G)
    {y : V} (hy : G.degree y = 5)
    (h4 : ∀ v, G.Adj y v → G.degree v ≠ 4)
    (h5 : ∀ v, G.Adj y v → G.degree v ≠ 5)
    (hMid : (MidFiveSlots G y).card = 2) :
    (fullNeighbours G y).card = 4 ∨ (fullNeighbours G y).card = 5 := by
  classical
  let F := fullNeighbours G y
  let S := (G.neighborFinset y).filter (fun v => G.degree v = 6)
  have hpart := r68_five_six_full_partition hc hy h4 h5
  change F.card + S.card = 5 at hpart
  have hFmin : 2 ≤ F.card := five_full_count_ge_two_R41 hc hy
  change 2 ≤ F.card at hFmin
  have hFmax : F.card ≤ 5 := r65_full_card_le_five hy
  change F.card ≤ 5 at hFmax
  have hPsub : PNeighbours G y ⊆ F := by
    intro w hw
    obtain ⟨hwR,e⟩ := mem_filter.mp hw
    obtain ⟨_,hR⟩ := mem_filter.mp hwR
    obtain ⟨dw,z,hz,hL⟩ := hR
    exact (mem_fullNeighbours G y w).2 ⟨e,dw⟩
  have hPdis : Disjoint (PNeighbours G y) (MidFiveSlots G y) := by
    apply disjoint_left.mpr
    intro w hp hm
    have hwF := hPsub hp
    have hpR : w ∈ ActualFiveReceivers G := (mem_filter.mp hp).1
    have hlow1 := (five_receiver_iff_one_on_edge hc hy hwF).1 hpR
    have hlow3 := (mem_filter.mp hm).2.1
    omega
  have hF2 : F.card ≠ 2 := by
    intro h2
    have hMidEq : MidFiveSlots G y = F :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [hMid,h2])
    have hPempty : PNeighbours G y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hp
      have hwF := hPsub hp
      have hwM : w ∈ MidFiveSlots G y := hMidEq.symm ▸ hwF
      exact (disjoint_left.mp hPdis) hp hwM
    have htwo := five_two_full_two_receivers hc hy h2 h4
    rw [hPempty,card_empty] at htwo
    omega
  have hF3 : F.card ≠ 3 := by
    intro h3
    have hS2 : S.card = 2 := by omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by rw [hS2]; omega)
    obtain ⟨s,hs,hsx⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x}:Finset V).card < S.card by simp [hS2])
    have hsx' : s ≠ x := by
      intro h
      apply hsx
      simp [h]
    have exy : G.Adj x y := ((G.mem_neighborFinset y x).1 (mem_filter.mp hx).1).symm
    have esy : G.Adj y s := (G.mem_neighborFinset y s).1 (mem_filter.mp hs).1
    have dx : G.degree x = 6 := (mem_filter.mp hx).2
    have ds : G.degree s = 6 := (mem_filter.mp hs).2
    have stem : (FanRoot G x y).Adj y s :=
      (fanRoot_adj_of_ne esy.symm hsx' esy.ne.symm).symm
    let R : TwoSixPaymentRoot G x y s :=
      { edge := exy
        dx := dx
        dy := hy
        ds := ds
        sx := hsx'
        stemS := stem
        count := by change 3 ≤ F.card; omega
      }
    obtain ⟨u,v,huv,hEq⟩ := card_eq_two.mp hMid
    have huM : u ∈ MidFiveSlots G y := by rw [hEq]; simp
    have hvM : v ∈ MidFiveSlots G y := by rw [hEq]; simp
    have huF := (mem_filter.mp huM).1
    have hvF := (mem_filter.mp hvM).1
    have hu3 := (mem_filter.mp huM).2.1
    have hv3 := (mem_filter.mp hvM).2.1
    exact no_double_six_two_triple_supports hc R h3 huF hvF huv (by omega) (by omega)
  change F.card = 4 ∨ F.card = 5
  omega


/-- The q=2 owner charge levels from the exact weighted slot identity.
The no-Q4 condition splits every full support into a good or triple
slot; the two triple slots then force the sharp 2/3 and 7/6 levels. -/
theorem q2_owner_charge_bounds
    (hc : SevenCritical G) (hC : clmzC G = ∅)
    (hQ4 : ∀ w, G.degree w = 7 → (lowHits G w).card ≠ 4)
    {y : V} (hy : G.degree y = 5)
    (h4 : ∀ v, G.Adj y v → G.degree v ≠ 4)
    (h5 : ∀ v, G.Adj y v → G.degree v ≠ 5)
    (hMid : (MidFiveSlots G y).card = 2) :
    ((fullNeighbours G y).card = 4 ∧ (2/3:ℚ) ≤ clmzCharge G y) ∨
    ((fullNeighbours G y).card = 5 ∧ (7/6:ℚ) ≤ clmzCharge G y) := by
  classical
  let F := fullNeighbours G y
  have hdegree := q2_owner_full_degree hc hy h4 h5 hMid
  have hUnion : GoodFiveSlots G y ∪ MidFiveSlots G y = F := by
    ext w
    constructor
    · intro hw
      rcases mem_union.mp hw with hg | hm
      · exact (mem_filter.mp hg).1
      · exact (mem_filter.mp hm).1
    · intro hwF
      obtain ⟨eyw,dw⟩ := (mem_fullNeighbours G y w).1 hwF
      have hlow : y ∈ lowHits G w :=
        (mem_lowHits G w y).2 ⟨eyw.symm, by rw [hy]⟩
      have hpos : 0 < (lowHits G w).card :=
        card_pos.mpr ⟨y,hlow⟩
      have hcap := full_lowHits_bound G hc dw eyw.symm
      have hne4 := hQ4 w dw
      have hle3 : (lowHits G w).card ≤ 3 := by omega
      have hnC : w ∉ clmzC G := by
        intro hwC
        simpa [hC] using hwC
      by_cases h3 : (lowHits G w).card = 3
      · exact mem_union_right _ (mem_filter.mpr ⟨hwF,⟨h3,hnC⟩⟩)
      · have hle2 : (lowHits G w).card ≤ 2 := by omega
        exact mem_union_left _ (mem_filter.mpr ⟨hwF,⟨hle2,hnC⟩⟩)
  have hdis : Disjoint (GoodFiveSlots G y) (MidFiveSlots G y) := by
    apply disjoint_left.mpr
    intro w hg hm
    have h2 := (mem_filter.mp hg).2.1
    have h3 := (mem_filter.mp hm).2.1
    omega
  have hcount : (GoodFiveSlots G y).card + (MidFiveSlots G y).card = F.card := by
    have hh := congrArg Finset.card hUnion
    rw [card_union_of_disjoint hdis] at hh
    exact hh
  have hG : (GoodFiveSlots G y).card + 2 = F.card := by
    rw [hMid] at hcount
    exact hcount
  have hI := five_weighted_capacity_identity_R42 hc hy h4
  rw [r68_C_neighbours_empty hC y, card_empty, hMid] at hI
  have hp : (0:ℚ) ≤ (PNeighbours G y).card := by positivity
  rcases hdegree with h4F | h5F
  · have hg2 : (GoodFiveSlots G y).card = 2 := by
      rw [h4F] at hG
      omega
    have hI' := hI
    rw [h4F,hg2] at hI'
    norm_num at hI'
    left
    exact ⟨h4F, by linarith⟩
  · have hg3 : (GoodFiveSlots G y).card = 3 := by
      rw [h5F] at hG
      omega
    have hI' := hI
    rw [h5F,hg3] at hI'
    norm_num at hI'
    right
    exact ⟨h5F, by linarith⟩


/-- Three independent q=2 owners exhaust the excess-two budget only
when every owner is single-six and has charge exactly 2/3. -/
theorem q2_three_owner_budget_forces_single_six
    (A : Finset V) (hA : A.card = 3)
    (hBudget : (∑ y ∈ A, clmzCharge G y) ≤ 2)
    (hLocal : ∀ y ∈ A,
      ((fullNeighbours G y).card = 4 ∧ (2/3:ℚ) ≤ clmzCharge G y) ∨
      ((fullNeighbours G y).card = 5 ∧ (7/6:ℚ) ≤ clmzCharge G y)) :
    ∀ y ∈ A, (fullNeighbours G y).card = 4 ∧ clmzCharge G y = 2/3 := by
  classical
  have hpoint : ∀ y ∈ A, (2/3:ℚ) ≤ clmzCharge G y := by
    intro y hy
    rcases hLocal y hy with h | h
    · exact h.2
    · linarith
  have hconst : (∑ y ∈ A, (2/3:ℚ)) = 2 := by
    simp [hA]
    norm_num
  intro y hy
  rcases hLocal y hy with h4 | h5
  · have hle : clmzCharge G y ≤ (2/3:ℚ) := by
      by_contra hn
      have hlt : (2/3:ℚ) < clmzCharge G y := lt_of_not_ge hn
      have hstrict : (∑ z ∈ A, (2/3:ℚ)) <
          ∑ z ∈ A, clmzCharge G z := by
        apply Finset.sum_lt_sum
        · exact hpoint
        · exact ⟨y,hy,hlt⟩
      linarith
    exact ⟨h4.1, le_antisymm hle h4.2⟩
  · have hlt : (2/3:ℚ) < clmzCharge G y := by linarith
    have hstrict : (∑ z ∈ A, (2/3:ℚ)) <
        ∑ z ∈ A, clmzCharge G z := by
      apply Finset.sum_lt_sum
      · exact hpoint
      · exact ⟨y,hy,hlt⟩
    linarith

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.q2_owner_full_degree

#print axioms Main7A2.Lean1R143.q2_owner_charge_bounds

#print axioms Main7A2.Lean1R143.q2_three_owner_budget_forces_single_six
