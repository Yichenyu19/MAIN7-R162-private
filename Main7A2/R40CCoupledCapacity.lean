import Main7A2.R40CQuarticOwnerCounting
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- All good full neighbours of a six attached to a private quartic
belong to the real clean/private-quartic pool. -/
theorem r40c_six_good_pool (hc : SevenCritical G)
    {s : V} (hs : s ∈ PrivateQuarticSix G) :
    3 ≤ neighboursIn G (ActualClean G ∪ PrivateQuarticSupports G) s := by
  classical
  obtain ⟨hs6,v,hv,e⟩ := mem_filter.mp hs
  have hd6 := (mem_degreeClass G s 6).1 hs6
  have hv4 := (mem_degreeClass G v 4).1 (mem_filter.mp hv).1
  let F := (fullNeighbours G s).filter (fun w => lowHits G w ⊆ {v})
  have hf : 3 ≤ F.card := r39c_six_four_three_good hc (show SixFourRoot G v s from ⟨e,hv4,hd6⟩)
  have hsub : F ⊆ (ActualClean G ∪ PrivateQuarticSupports G).filter (G.Adj s) := by
    intro w hw
    obtain ⟨hwF,hwL⟩ := mem_filter.mp hw
    obtain ⟨esw,hw7⟩ := (mem_fullNeighbours G s w).1 hwF
    refine mem_filter.mpr ⟨?_,esw⟩
    by_cases h0 : (lowHits G w).card = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hw7,h0⟩)
    · obtain ⟨z,hz⟩ := card_ne_zero.mp h0
      have he : z = v := mem_singleton.mp (hwL hz)
      subst z
      have hL : lowHits G w = {v} := Subset.antisymm hwL (singleton_subset_iff.mpr hz)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hw7,v,hv4,hL⟩)
  have hh := card_le_card hsub
  rw [r35c_neighboursIn_card]
  omega

theorem r40c_six_clean_pool (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 2)
    (hgap : (clmzC G).card ≤ 2*(ActualFiveReceivers G).card + 1)
    {s : V} (hs : s ∈ PrivateQuarticSix G) :
    1 ≤ neighboursIn G (ActualClean G) s := by
  classical
  obtain ⟨hs6,v,hv,e⟩ := mem_filter.mp hs
  obtain ⟨hv4,hp⟩ := mem_filter.mp hv
  have hd := (mem_degreeClass G v 4).1 hv4
  have h6 := (mem_degreeClass G s 6).1 hs6
  have hf := (r40c_private_four_gap_one_two_full G hc hS hC hz hgap hd hp).1
  exact r39c_two_full_quartic_six_has_clean G hc hd h6 e hf

/-- A quartic-support slot consumed by a mandatory six neighbour
cannot also pay a deficient cubic support. -/
theorem r40c_deficit_quartic_six_capacity (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) :
    ((DeficientCubicSupports G).card : ℤ) +
      edgesBetween G (PrivateQuarticSix G) (PrivateQuarticSupports G) ≤
      6*((PrivateQuarticSupports G).card : ℤ) := by
  classical
  let D := DeficientCubicSupports G
  let S := PrivateQuarticSix G
  let Q := PrivateQuarticSupports G
  have hD7 (y : V) (hy : y ∈ D) : G.degree y = 7 :=
    (mem_degreeClass G y 7).1 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hy).1).1).1
  have hS6 (s : V) (hs : s ∈ S) : G.degree s = 6 :=
    (mem_degreeClass G s 6).1 (mem_filter.mp hs).1
  have hDS : Disjoint D S := by
    apply disjoint_left.mpr
    intro v hv hs
    have hd := hD7 v hv
    have h6 := hS6 v hs
    omega
  have hD : (D.card : ℤ) ≤ edgesBetween G D Q := by
    unfold edgesBetween
    have hh := sum_le_sum (s := D) (fun y hy => show (1:ℤ) ≤ neighboursIn G Q y from by
      obtain ⟨w,hw,eyw⟩ := r40c_deficient_has_quartic_support G hc hS hy
      have hm : w ∈ Q.filter (G.Adj y) := mem_filter.mpr ⟨hw,eyw⟩
      have hp := card_pos.mpr (show (Q.filter (G.Adj y)).Nonempty from ⟨w,hm⟩)
      rw [r35c_neighboursIn_card]
      omega)
    simpa using hh
  have hcap : edgesBetween G Q (D ∪ S) ≤ 6*(Q.card : ℤ) := by
    unfold edgesBetween
    calc
      _ ≤ ∑ w ∈ Q, (6:ℤ) := by
        apply sum_le_sum
        intro w hw
        obtain ⟨_,hw7,z,hz,hL⟩ := mem_filter.mp hw
        have hzL : z ∈ lowHits G w := by rw [hL]; simp
        have ez := ((mem_lowHits G w z).1 hzL).1
        have hsub : (D ∪ S).filter (G.Adj w) ⊆ (G.neighborFinset w).erase z := by
          intro u hu
          obtain ⟨huU,eu⟩ := mem_filter.mp hu
          refine mem_erase.mpr ⟨?_,(G.mem_neighborFinset w u).2 eu⟩
          intro h
          subst u
          rcases mem_union.mp huU with h | h
          · have hh := hD7 z h
            omega
          · have hh := hS6 z h
            omega
        have h := card_le_card hsub
        rw [card_erase_of_mem ((G.mem_neighborFinset w z).2 ez),SimpleGraph.card_neighborFinset_eq_degree,hw7] at h
        rw [r35c_neighboursIn_card]
        omega
      _ = _ := by simp [mul_comm]
  have hsum : edgesBetween G (D ∪ S) Q = edgesBetween G D Q + edgesBetween G S Q := by
    unfold edgesBetween
    exact sum_union hDS
  have he := edgesBetween_comm G (D ∪ S) Q
  change (D.card : ℤ) + edgesBetween G S Q ≤ 6*(Q.card : ℤ)
  omega

/-- Coupled six and deficient-cubic capacities, with no overlap
in the charged physical slots. -/
theorem r40c_gap_one_coupled_budget (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 2)
    (hgap : (clmzC G).card ≤ 2*(ActualFiveReceivers G).card + 1) :
    let k := (clmzC G).card
    let p := (ActualFiveReceivers G).card
    let g := (degreeClass G 3).card
    let m := (PrivateQuarticOwners G).card
    1 ≤ m ∧ 2*k + 3*g + 2*m ≤ 14 + 6*p ∧
      k + 6*g ≤ 14 + 6*p + 6*m := by
  classical
  dsimp only
  let S := PrivateQuarticSix G
  let Z := ActualClean G
  let Q := PrivateQuarticSupports G
  have hs6 (s : V) (hs : s ∈ S) : G.degree s = 6 :=
    (mem_degreeClass G s 6).1 (mem_filter.mp hs).1
  have hZQ : Disjoint Z Q := by
    apply disjoint_left.mpr
    intro w hwZ hwQ
    obtain ⟨_,_,h0⟩ := mem_filter.mp hwZ
    obtain ⟨_,_,v,_,hL⟩ := mem_filter.mp hwQ
    rw [hL,card_singleton] at h0
    omega
  have hZ : (S.card : ℤ) ≤ edgesBetween G S Z := by
    unfold edgesBetween
    have h := sum_le_sum (s := S) (fun s hs => r40c_six_clean_pool G hc hS hC hz hgap hs)
    simpa [Z] using h
  have hgood : 3*(S.card : ℤ) ≤ edgesBetween G S (Z ∪ Q) := by
    unfold edgesBetween
    have h := sum_le_sum (s := S) (fun s hs => r40c_six_good_pool G hc hs)
    simpa [Z,Q,mul_comm] using h
  have hsum : edgesBetween G (Z ∪ Q) S = edgesBetween G Z S + edgesBetween G Q S := by
    unfold edgesBetween
    exact sum_union hZQ
  have he0 := edgesBetween_comm G S (Z ∪ Q)
  have he1 := edgesBetween_comm G S Z
  have he2 := edgesBetween_comm G S Q
  have hcap := r40c_deficit_quartic_six_capacity G hc hS
  have hbudget := r40c_two_clean_deficit_reserved G hc hS hC hz S hs6
  have hQc := r40c_quartic_support_count G hc hS hC hz hgap
  have hSc := r40c_quartic_six_count G hc hS hC hz hgap
  have hqpos := card_pos.mpr (r40c_two_clean_requires_private_four G hc hS hC hz)
  have hd := card_le_card (show DeficientCubicSupports G ⊆ privateCubicSupports G from filter_subset _ _)
  have hl := r35c_private_cubic_slots G hc hS (r34c_B_empty_of_C G hc hS hC)
  change S.card = 2*(PrivateQuarticOwners G).card at hSc
  change Q.card = 2*(PrivateQuarticOwners G).card at hQc
  change (DeficientCubicSupports G).card ≤ (privateCubicSupports G).card at hd
  change ((DeficientCubicSupports G).card : ℤ) + edgesBetween G S Q ≤ 6*(Q.card : ℤ) at hcap
  change ((clmzC G).card : ℤ) + 6*((degreeClass G 3).card : ℤ) + edgesBetween G S Z ≤
    14 + 6*((ActualFiveReceivers G).card : ℤ) + (DeficientCubicSupports G).card at hbudget
  change 0 < Q.card at hqpos
  have hScZ : (S.card : ℤ) = 2*((PrivateQuarticOwners G).card : ℤ) := by exact_mod_cast hSc
  have hQcZ : (Q.card : ℤ) = 2*((PrivateQuarticOwners G).card : ℤ) := by exact_mod_cast hQc
  rw [hQc] at hqpos
  rw [hScZ] at hZ hgood
  rw [hQcZ] at hcap
  rw [he0,hsum,← he1,← he2] at hgood
  refine ⟨by omega, ?_, ?_⟩
  · omega
  · omega

/-- Three parameter pairs survive, each with an exact cubic count.
In particular k=6,p=3 is excluded by the coupled physical budget. -/
theorem r40c_two_clean_final_three_signatures (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 2) :
    let k := (clmzC G).card
    let p := (ActualFiveReceivers G).card
    let g := (degreeClass G 3).card
    (p = 1 ∧ k = 3 ∧ g = 3) ∨
    (p = 1 ∧ k = 4 ∧ g = 4) ∨
    (p = 2 ∧ k = 4 ∧ g = 4) := by
  dsimp only
  have h := r40c_two_clean_pruned_signatures G hc hS hC hz
  dsimp only at h
  rcases h with h | h | h | h
  · have hb := r40c_gap_one_coupled_budget G hc hS hC hz (by omega)
    dsimp only at hb
    omega
  · omega
  · have hb := r40c_gap_one_coupled_budget G hc hS hC hz (by omega)
    dsimp only at hb
    omega
  · have hb := r40c_gap_one_coupled_budget G hc hS hC hz (by omega)
    dsimp only at hb
    omega

end Main7A2
#print axioms Main7A2.r40c_six_good_pool
#print axioms Main7A2.r40c_six_clean_pool
#print axioms Main7A2.r40c_deficit_quartic_six_capacity
#print axioms Main7A2.r40c_gap_one_coupled_budget
#print axioms Main7A2.r40c_two_clean_final_three_signatures
