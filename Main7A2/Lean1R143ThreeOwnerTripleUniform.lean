import Main7A2.Lean1R143IndependentQ1Short
import Main7A2.Lean1R143IndependentQ2Terminal
import Main7A2.AuditR99SigmaReceiverClosed
import Main7A2.AuditR97DoubleQuarticBound

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000

namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- With exactly three five-owners, every physical triple support
is common to all of them, not merely of equal cardinality. -/
theorem three_owner_mid_uniform (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hA : (FiveVertices G).card = 3)
    {y z : V} (hy : y ∈ FiveVertices G) (hz : z ∈ FiveVertices G) :
    MidFiveSlots G y = MidFiveSlots G z := by
  classical
  have hsub (x u : V) (hx : x ∈ FiveVertices G) (hu : u ∈ FiveVertices G) :
      MidFiveSlots G x ⊆ MidFiveSlots G u := by
    intro w hw
    obtain ⟨hwF,h3,hnC⟩ := mem_filter.mp hw
    obtain ⟨exw,dw⟩ := (mem_fullNeighbours G x w).1 hwF
    have hh := three_owner_large_low_subset hc hS dw (by omega)
    have he : lowHits G w = FiveVertices G :=
      eq_of_subset_of_card_le hh (by omega)
    have euw := ((mem_lowHits G w u).1 (he.symm ▸ hu)).1.symm
    exact mem_filter.mpr ⟨(mem_fullNeighbours G u w).2 ⟨euw,dw⟩,h3,hnC⟩
  exact Subset.antisymm (hsub y z hy hz) (hsub z y hz hy)

/-- When at least three triple slots occur, a marked owner would
violate the actual three-common-full theorem. Thus all five
neighbours of every owner are full. -/
theorem three_owner_many_triples_all_high (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hA : (FiveVertices G).card = 3)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    {y : V} (hy : y ∈ FiveVertices G) (hm : 3 ≤ (MidFiveSlots G y).card) :
    (fullNeighbours G y).card = 5 := by
  classical
  have dy := (mem_filter.mp hy).2
  have hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4 :=
    fun v e d => r44c_no_tight45 G hc hS d dy e.symm
  have hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5 :=
    fun v e d => hind y hy v (mem_filter.mpr ⟨mem_univ _,d⟩) e
  have hpart := r68_five_six_full_partition hc dy hn4 hn5
  by_contra hn
  let S := (G.neighborFinset y).filter (fun v => G.degree v = 6)
  change (fullNeighbours G y).card + S.card = 5 at hpart
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨z,hz,hzy⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y}:Finset V).card < (FiveVertices G).card by simp [hA])
  have hzy' : z ≠ y := fun e => hzy (by simp [e])
  have dz := (mem_filter.mp hz).2
  have ds := (mem_filter.mp hs).2
  have eys := (G.mem_neighborFinset y s).1 (mem_filter.mp hs).1
  have hzs : z ≠ s := by intro e; rw [e,ds] at dz; omega
  have hb := ProtectedRouting.three_high_common_bound hc hS eys dy ds hzy' hzs
    (hind y hy z hz) (by omega : G.degree z ≤ 5)
  have he := three_owner_mid_uniform hc hS hA hy hz
  have hsub : MidFiveSlots G y ⊆ (fullNeighbours G y).filter (G.Adj z) := by
    intro w hw
    have hwz : w ∈ MidFiveSlots G z := he ▸ hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).1,
      ((mem_fullNeighbours G z w).1 (mem_filter.mp hwz).1).1⟩
  have hcard := card_le_card hsub
  omega

/-- All-high equality for >=3 triples: every owner must have all five
full supports triple, and every owner pays precisely 2/3. -/
theorem three_owner_many_triples_equality (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hA : (FiveVertices G).card = 3)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    (hm : ∀ y ∈ FiveVertices G, 3 ≤ (MidFiveSlots G y).card) :
    (∀ y ∈ FiveVertices G, MidFiveSlots G y = fullNeighbours G y ∧
      clmzCharge G y = 2/3 ∧ PNeighbours G y = ∅) ∧
    ActualClean G = ∅ ∧ PrivateQuarticSupports G = ∅ := by
  classical
  let A := FiveVertices G
  have hC := r67_C_empty_low_excess hc hS
  have hbudget := r97_exact_ordinary_budget hc hS
  have hz0 : (0:ℚ) ≤ (ActualClean G).card := by positivity
  have hn0 : (0:ℚ) ≤ (PrivateQuarticSupports G).card := by positivity
  have hloc (y : V) (hy : y ∈ A) :
      clmzCharge G y = 3/2 - ((MidFiveSlots G y).card:ℚ)/6 +
        ((PNeighbours G y).card:ℚ)/2 ∧ (MidFiveSlots G y).card ≤ 5 := by
    have dy := (mem_filter.mp hy).2
    have hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4 :=
      fun v e d => r44c_no_tight45 G hc hS d dy e.symm
    have hf := three_owner_many_triples_all_high hc hS hA hind hy (hm y hy)
    have hp := three_owner_good_mid_card hc hS hA dy
    have hq : ((GoodFiveSlots G y).card:ℚ) + (MidFiveSlots G y).card = 5 := by
      exact_mod_cast (show (GoodFiveSlots G y).card+(MidFiveSlots G y).card=5 by omega)
    have hi := five_weighted_capacity_identity_R42 hc dy hn4
    rw [r68_C_neighbours_empty hC y,card_empty,hf] at hi
    norm_num at hi
    exact ⟨by linarith,by omega⟩
  have hpoint (y : V) (hy : y ∈ A) : (2/3:ℚ) ≤ clmzCharge G y := by
    obtain ⟨he,hm5⟩ := hloc y hy
    have hmq : ((MidFiveSlots G y).card:ℚ) ≤ 5 := by exact_mod_cast hm5
    have hp : (0:ℚ) ≤ (PNeighbours G y).card := by positivity
    linarith
  have hconst : (∑ y ∈ A, (2/3:ℚ)) = 2 := by
    change (∑ y ∈ FiveVertices G, (2/3:ℚ)) = 2
    rw [sum_const,nsmul_eq_mul,hA]
    norm_num
  have hs := sum_le_sum (s:=A) hpoint
  rw [hconst] at hs
  change 2 ≤ (∑ y ∈ FiveVertices G, clmzCharge G y) at hs
  have hze : ((ActualClean G).card:ℚ) = 0 := by linarith
  have hne : ((PrivateQuarticSupports G).card:ℚ) = 0 := by linarith
  refine ⟨?_,card_eq_zero.mp (by exact_mod_cast hze),card_eq_zero.mp (by exact_mod_cast hne)⟩
  intro y hy
  have hcharge : clmzCharge G y = 2/3 := by
    apply le_antisymm _ (hpoint y hy)
    by_contra hn
    have hh := sum_lt_sum hpoint ⟨y,hy,lt_of_not_ge hn⟩
    rw [hconst] at hh
    change 2 < (∑ z ∈ FiveVertices G, clmzCharge G z) at hh
    linarith
  obtain ⟨he,hm5⟩ := hloc y hy
  have hmq : ((MidFiveSlots G y).card:ℚ) ≤ 5 := by exact_mod_cast hm5
  have hp : (0:ℚ) ≤ (PNeighbours G y).card := by positivity
  have hM : ((MidFiveSlots G y).card:ℚ) = 5 := by linarith
  have hP : ((PNeighbours G y).card:ℚ) = 0 := by linarith
  have hf := three_owner_many_triples_all_high hc hS hA hind hy (hm y hy)
  refine ⟨eq_of_subset_of_card_le (filter_subset _ _) ?_,hcharge,
    card_eq_zero.mp (by exact_mod_cast hP)⟩
  have hn : (MidFiveSlots G y).card = 5 := by exact_mod_cast hM
  omega

/-- The >=3 triple branch returns to the already verified minimum
degree-five domain, by exact support and receiver budgets. -/
theorem three_owner_many_triples_min_five (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hA : (FiveVertices G).card = 3)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    (hm : ∀ y ∈ FiveVertices G, 3 ≤ (MidFiveSlots G y).card) :
    ∀ v, 5 ≤ G.degree v := by
  classical
  obtain ⟨hrows,hZ,hN⟩ := three_owner_many_triples_equality hc hS hA hind hm
  have hP : ActualFiveReceivers G = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨_,dw,y,dy,hL⟩ := mem_filter.mp hw
    have hy : y ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,dy⟩
    have hyL : y ∈ lowHits G w := by rw [hL]; simp
    have eyw := ((mem_lowHits G w y).1 hyL).1.symm
    have hp : w ∈ PNeighbours G y := mem_filter.mpr ⟨hw,eyw⟩
    rw [(hrows y hy).2.2] at hp
    exact notMem_empty w hp
  have hb : MixedOwned G = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have h2 := (r97_mixed_exact hc hS hw).1
    obtain ⟨h7,hF,_⟩ := mem_filter.mp hw
    rw [r35c_neighboursIn_card] at hF
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((FiveVertices G).filter (G.Adj w)).card by omega)
    obtain ⟨hyA,ey⟩ := mem_filter.mp hy
    have hwF := (mem_fullNeighbours G y w).2 ⟨ey.symm,(mem_degreeClass G w 7).1 h7⟩
    have hwM : w ∈ MidFiveSlots G y := (hrows y hyA).1.symm ▸ hwF
    have h3 := (mem_filter.mp hwM).2.1
    omega
  have h4 := (r97_quartic_boundary_even hc hS).2.1
  rw [hN,hb,card_empty] at h4
  have h3 := r99_no_cubic_without_private_five hc hS hP
  intro v
  have hmin := r68_ordinary_min_degree hc hS v
  by_contra hn
  have hcases : G.degree v = 3 ∨ G.degree v = 4 := by omega
  rcases hcases with d3 | d4
  · have hv : v ∈ degreeClass G 3 := (mem_degreeClass G v 3).2 d3
    have hp := card_pos.mpr ⟨v,hv⟩
    omega
  · have hv : v ∈ degreeClass G 4 := (mem_degreeClass G v 4).2 d4
    have hp := card_pos.mpr ⟨v,hv⟩
    omega

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.three_owner_mid_uniform
#print axioms Main7A2.Lean1R143.three_owner_many_triples_min_five
