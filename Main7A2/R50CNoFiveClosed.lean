import Main7A2.R50CFourPoolPositiveClosed
open Finset Main7 Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem r50c_four_pool_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s p : V} (R : FourSixRoot G s p)
    {U : Finset V} (hU : ∀ u ∈ U, G.degree u = 7 ∧ G.Adj s u)
    (hcard : U.card = 4)
    (hpart : degreeClass G 7 = U ∪ privateCubicSupports G)
    (hF : (fullNeighbours G p).Nonempty) : False := by
  classical
  by_cases hg : 0 < (degreeClass G 3).card
  · exact r50c_four_pool_positive_cubic_impossible hc hS R hU hcard hpart hg
  have hL := r35c_private_cubic_slots G hc hS (no_B_at_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty] at hL
  have hL0 : privateCubicSupports G = ∅ := card_eq_zero.mp (by omega)
  rw [hL0,union_empty] at hpart
  obtain ⟨w,hw⟩ := hF
  obtain ⟨epw,hw7⟩ := (mem_fullNeighbours G p w).1 hw
  have hwU : w ∈ U := hpart ▸ (mem_degreeClass G w 7).2 hw7
  have hval := full_count_val G hc epw.symm
  rw [R.dy,r35c_neighboursIn_card,hpart] at hval
  have hs : U.filter (G.Adj w) ⊆ U.erase w := by
    intro u hu
    obtain ⟨huU,ewu⟩ := mem_filter.mp hu
    exact mem_erase.mpr ⟨ewu.ne.symm,huU⟩
  have h := card_le_card hs
  rw [card_erase_of_mem hwU,hcard] at h
  omega

theorem r50c_H_or_P_closed (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅) {p : V} (hp : G.degree p = 4)
    (hf : (fullNeighbours G p).card = 2 ∨ (fullNeighbours G p).card = 3) : False := by
  classical
  obtain ⟨s,hs,hsF⟩ := exists_mem_notMem_of_card_lt_card
    (show (fullNeighbours G p).card < (G.neighborFinset p).card by
      rw [SimpleGraph.card_neighborFinset_eq_degree,hp]; omega)
  have eps := (G.mem_neighborFinset p s).1 hs
  have hsum := critical_adj_degree_sum G hc eps
  have hmax := hc.max_degree_le s
  have hn5 : G.degree s ≠ 5 := fun h => r44c_no_tight45 G hc hS hp h eps
  have hn7 : G.degree s ≠ 7 := fun h => hsF ((mem_fullNeighbours G p s).2 ⟨eps,h⟩)
  have hs6 : G.degree s = 6 := by omega
  let R : FourSixRoot G s p := ⟨eps.symm,hs6,hp⟩
  let U := fullNeighbours G p ∪ ActualClean G
  have hQ : degreeClass G 4 = {p} := by
    rcases hf with h | h
    · have hH : (TwoSixQuartics G).Nonempty := ⟨p,mem_filter.mpr ⟨(mem_degreeClass G p 4).2 hp,h⟩⟩
      have hcard := r48c_H_unique_quartic G hc hS hF hH
      symm
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr ((mem_degreeClass G p 4).2 hp))
      rw [hcard,card_singleton]
    · exact r47c_P_unique_quartic G hc hS hF hp h
  have hdis : Disjoint (fullNeighbours G p) (ActualClean G) := by
    apply disjoint_left.mpr
    intro w hw hwZ
    have e := ((mem_fullNeighbours G p w).1 hw).1
    have hm := (mem_lowHits G w p).2 ⟨e.symm,by omega⟩
    have hpos := card_pos.mpr (show (lowHits G w).Nonempty from ⟨p,hm⟩)
    have hzero := (mem_filter.mp hwZ).2.2
    omega
  have hUcard : U.card = 4 := by
    dsimp [U]
    rw [card_union_of_disjoint hdis]
    rcases hf with h | h
    · rw [h,r46c_H_forces_two_clean G hc hS hp h]
    · rw [h,(r47c_P_profile G hc hS hF hp h).1]
  have hU (u : V) (hu : u ∈ U) : G.degree u = 7 ∧ G.Adj s u := by
    have hu7 : G.degree u = 7 := by
      rcases mem_union.mp hu with hu | hu
      · exact ((mem_fullNeighbours G p u).1 hu).2
      · exact (mem_filter.mp hu).2.1
    refine ⟨hu7,?_⟩
    rcases hf with h | h
    · exact r47c_H_pool_complete G hc hS hp hs6 eps h u hu
    · exact r48c_P_pool_complete G hc hS hF hp hs6 eps h u hu
  have hpart := r50c_unique_quartic_full_partition G hc hS hF hp hQ
  exact r50c_four_pool_impossible G hc hS R hU hUcard hpart
    (card_pos.mp (show 0 < (fullNeighbours G p).card by omega))

theorem r50c_no_five_closed (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅) : False := by
  classical
  apply r49c_F_closed G hc hS hF
  intro v hv
  have h := r45c_no_five_four_types G hc hS hF hv
  dsimp only at h
  rcases h with h | h | h
  · exact False.elim (r50c_H_or_P_closed G hc hS hF hv (.inl h.1))
  · exact False.elim (r50c_H_or_P_closed G hc hS hF hv (.inr h.1))
  · exact h.1

end Main7A2
#print axioms Main7A2.r50c_four_pool_impossible
#print axioms Main7A2.r50c_H_or_P_closed
#print axioms Main7A2.r50c_no_five_closed
