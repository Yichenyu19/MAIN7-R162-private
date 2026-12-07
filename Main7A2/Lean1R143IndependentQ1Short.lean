import Main7A2.Lean1R143CoverageComplete
import Main7A2.AuditR97OrdinaryExactBudget

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000

namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem three_owner_large_low_subset (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {w : V} (dw : G.degree w = 7) (h3 : 3 ≤ (lowHits G w).card) :
    lowHits G w ⊆ FiveVertices G := by
  intro z hz
  obtain ⟨e,dz⟩ := (mem_lowHits G w z).1 hz
  have hlo := r68_ordinary_min_degree hc hS z
  have d5 : G.degree z = 5 := by
    by_contra hn
    by_cases d3 : G.degree z = 3
    · have he := r68_cubic_neighbour_private hc hS d3 e.symm
      rw [he,card_singleton] at h3
      omega
    · have d4 : G.degree z = 4 := by omega
      have h := r95_quartic_Q3_closed hc hS d4
        ((mem_fullNeighbours G z w).2 ⟨e.symm,dw⟩)
      omega
  exact mem_filter.mpr ⟨mem_univ _,d5⟩

/-- Exact Good/Mid partition for three physical five owners, even if
the owner itself is all-high. -/
theorem three_owner_good_mid_card (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hA : (FiveVertices G).card = 3) {y : V} (dy : G.degree y = 5) :
    (GoodFiveSlots G y).card + (MidFiveSlots G y).card =
      (fullNeighbours G y).card := by
  classical
  have hC := r67_C_empty_low_excess hc hS
  have hU : GoodFiveSlots G y ∪ MidFiveSlots G y = fullNeighbours G y := by
    ext w
    constructor
    · intro hw
      rcases mem_union.mp hw with h | h <;> exact (mem_filter.mp h).1
    · intro hw
      obtain ⟨eyw,dw⟩ := (mem_fullNeighbours G y w).1 hw
      have hcap := full_lowHits_bound G hc dw eyw.symm
      have hle : (lowHits G w).card ≤ 3 := by
        by_contra hn
        have hh := card_le_card (three_owner_large_low_subset hc hS dw (by omega))
        omega
      have hnC : w ∉ clmzC G := by simp [hC]
      by_cases h3 : (lowHits G w).card = 3
      · exact mem_union_right _ (mem_filter.mpr ⟨hw,h3,hnC⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hw,by omega,hnC⟩)
  have hd : Disjoint (GoodFiveSlots G y) (MidFiveSlots G y) := by
    apply disjoint_left.mpr
    intro w hg hm
    have h2 := (mem_filter.mp hg).2.1
    have h3 := (mem_filter.mp hm).2.1
    omega
  have h := congrArg Finset.card hU
  rwa [card_union_of_disjoint hd] at h

/-- The strengthened R143 double-six bound rules out a no-private
double-six owner incident with a triple support, when there are exactly
three independent five owners. -/
theorem three_owner_q1_double_six_private (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hA : (FiveVertices G).card = 3)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    {y : V} (hy : y ∈ FiveVertices G)
    (hf : (fullNeighbours G y).card = 3) (hm : (MidFiveSlots G y).card = 1) :
    0 < (PNeighbours G y).card := by
  classical
  let A := FiveVertices G
  have dy := (mem_filter.mp hy).2
  have hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4 :=
    fun v e d => r44c_no_tight45 G hc hS d dy e.symm
  have hiso : ∀ v, G.Adj y v → G.degree v ≠ 5 :=
    fun v e d => hind y hy v (mem_filter.mpr ⟨mem_univ _,d⟩) e
  have hpart := r68_five_six_full_partition hc dy hn4 hiso
  have h6 : 2 ≤ ((G.neighborFinset y).filter (fun a => G.degree a = 6)).card := by omega
  have hgm := three_owner_good_mid_card hc hS hA dy
  have hg : (GoodFiveSlots G y).card = 2 := by omega
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (MidFiveSlots G y).card by omega)
  have htF := (mem_filter.mp ht).1
  have ht3 := (mem_filter.mp ht).2.1
  have dt := ((mem_fullNeighbours G y t).1 htF).2
  have hsub := three_owner_large_low_subset hc hS dt (by omega)
  have htA : lowHits G t = A := eq_of_subset_of_card_le hsub (by
    change (FiveVertices G).card ≤ (lowHits G t).card
    omega)
  by_contra hbad
  have hp0 : PNeighbours G y = ∅ := card_eq_zero.mp (by omega)
  have hgood : GoodFiveSlots G y ⊆
      (fullNeighbours G y).filter (fun w => FiveCredit G w = 1/2) := by
    intro w hw
    have hwF := (mem_filter.mp hw).1
    have hsmall := (mem_filter.mp hw).2.1
    obtain ⟨eyw,dw⟩ := (mem_fullNeighbours G y w).1 hwF
    have hhit := (mem_lowHits G w y).2 ⟨eyw.symm,by omega⟩
    have hpos := card_pos.mpr (show (lowHits G w).Nonempty from ⟨y,hhit⟩)
    have h2 : (lowHits G w).card = 2 := by
      by_contra hn
      have h1 : (lowHits G w).card = 1 := by omega
      have hp := (five_receiver_iff_one_on_edge hc dy hwF).2 h1
      have hmem : w ∈ PNeighbours G y := mem_filter.mpr ⟨hp,eyw⟩
      rw [hp0] at hmem
      exact notMem_empty w hmem
    rcases coverage_row_credit_cases hc hS (Subset.rfl : A ⊆ FiveVertices G) hy hwF with hc1 | ⟨hc2,_⟩
    · exfalso
      have hnum : neighboursIn G A w = 2 := by
        unfold FiveCredit at hc1
        rw [h2] at hc1
        norm_num at hc1
        have h : (neighboursIn G (FiveVertices G) w:ℚ) = 2 := by linarith
        exact_mod_cast h
      rw [r35c_neighboursIn_card] at hnum
      obtain ⟨z,hz,hzy⟩ := exists_mem_notMem_of_card_lt_card
        (show ({y}:Finset V).card < (A.filter (G.Adj w)).card by
          have hcard : (A.filter (G.Adj w)).card = 2 := by omega
          rw [hcard]
          simp)
      have hzA := (mem_filter.mp hz).1
      have dz := (mem_filter.mp hzA).2
      have hzy' : z ≠ y := fun h => hzy (by simp [h])
      have ezt : G.Adj z t := ((mem_lowHits G t z).1 (htA.symm ▸ hzA)).1.symm
      have ezw : G.Adj z w := (mem_filter.mp hz).2 |>.symm
      have htw : t ≠ w := by intro h; rw [h,h2] at ht3; omega
      have hh : ({t,w}:Finset V) ⊆ (fullNeighbours G y).filter (G.Adj z) := by
        intro v hv
        simp only [mem_insert,mem_singleton] at hv
        rcases hv with rfl|rfl
        · exact mem_filter.mpr ⟨htF,ezt⟩
        · exact mem_filter.mpr ⟨hwF,ezw⟩
      have hcard := card_le_card hh
      rw [card_pair htw] at hcard
      have hbound := Main7A2.Lean0R143.double_six_pair_common_full_card_le_one
        hc hS dy dz hzy'.symm (hind y hy z hzA) h6
      omega
    · exact mem_filter.mpr ⟨hwF,hc2⟩
  have hcard := card_le_card hgood
  have hcap := coverage_three_full_mixed_le_one hc hS dy hiso hf
  omega

theorem three_owner_q1_charge_ge_five_sixths (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hA : (FiveVertices G).card = 3)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    {y : V} (hy : y ∈ FiveVertices G) (hm : (MidFiveSlots G y).card = 1) :
    (5/6:ℚ) ≤ clmzCharge G y := by
  classical
  have dy := (mem_filter.mp hy).2
  have hC := r67_C_empty_low_excess hc hS
  have hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4 :=
    fun v e d => r44c_no_tight45 G hc hS d dy e.symm
  have hgm := three_owner_good_mid_card hc hS hA dy
  have hmin := five_full_count_ge_two_R41 hc dy
  have hp_le := card_le_card (r64_P_subset_good hc dy)
  have hf3 : 3 ≤ (fullNeighbours G y).card := by
    by_contra hn
    have hf2 : (fullNeighbours G y).card = 2 := by omega
    have hp := five_two_full_two_receivers hc dy hf2 hn4
    omega
  have hi := five_weighted_capacity_identity_R42 hc dy hn4
  rw [r68_C_neighbours_empty hC y,card_empty,hm] at hi
  have hp : (0:ℚ) ≤ (PNeighbours G y).card := by positivity
  have hgmQ : ((GoodFiveSlots G y).card:ℚ) + 1 = (fullNeighbours G y).card := by
    exact_mod_cast (show (GoodFiveSlots G y).card+1 = (fullNeighbours G y).card by omega)
  by_cases hf : (fullNeighbours G y).card = 3
  · have hp1 := three_owner_q1_double_six_private hc hS hA hind hy hf hm
    have hP : (1:ℚ) ≤ (PNeighbours G y).card := by exact_mod_cast hp1
    rw [hf] at hi hgmQ
    norm_num at hi hgmQ
    linarith
  · have hF : (4:ℚ) ≤ (fullNeighbours G y).card := by
      exact_mod_cast (show 4 ≤ (fullNeighbours G y).card by omega)
    linarith

/-- q=1 exclusion without the old charge case split. -/
theorem q1_three_independent_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hA : (FiveVertices G).card = 3)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    (hm : ∀ y ∈ FiveVertices G, (MidFiveSlots G y).card = 1) : False := by
  have h := sum_le_sum (s:=FiveVertices G) (fun y hy =>
    three_owner_q1_charge_ge_five_sixths hc hS hA hind hy (hm y hy))
  have hconst : (∑ y ∈ FiveVertices G, (5/6:ℚ)) = 5/2 := by
    rw [sum_const,nsmul_eq_mul,hA]
    norm_num
  rw [hconst] at h
  have hb := r97_exact_ordinary_budget hc hS
  have hz : (0:ℚ) ≤ (ActualClean G).card := by positivity
  have hN : (0:ℚ) ≤ (PrivateQuarticSupports G).card := by positivity
  linarith

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.three_owner_good_mid_card
#print axioms Main7A2.Lean1R143.three_owner_q1_double_six_private
#print axioms Main7A2.Lean1R143.three_owner_q1_charge_ge_five_sixths
#print axioms Main7A2.Lean1R143.q1_three_independent_impossible
