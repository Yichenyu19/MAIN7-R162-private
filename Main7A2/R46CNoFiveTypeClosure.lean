import Main7A2.R46CFourPrivateBound
import Main7A2.R46CSixFourFourGood
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem r46c_six_four_clean_lower (hc : SevenCritical G)
    {v s : V} (hv : G.degree v = 4) (hs : G.degree s = 6)
    (e : G.Adj v s) :
    (4:ℤ) ≤ ((fullNeighbours G v).card:ℤ) + neighboursIn G (ActualClean G) s := by
  classical
  let A := (fullNeighbours G s).filter (fun w => lowHits G w ⊆ {v})
  let Z := (ActualClean G).filter (G.Adj s)
  have hA : 4 ≤ A.card := r46c_six_four_four_good hc (show SixFourRoot G v s from ⟨e,hv,hs⟩)
  have hsub : A ⊆ fullNeighbours G v ∪ Z := by
    intro w hw
    obtain ⟨hwF,hL⟩ := mem_filter.mp hw
    obtain ⟨esw,hw7⟩ := (mem_fullNeighbours G s w).1 hwF
    by_cases h0 : (lowHits G w).card = 0
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw7,h0⟩,esw⟩)
    obtain ⟨u,hu⟩ := card_ne_zero.mp h0
    have he : u = v := mem_singleton.mp (hL hu)
    subst u
    exact mem_union_left _ ((mem_fullNeighbours G v w).2 ⟨((mem_lowHits G w v).1 hu).1.symm,hw7⟩)
  have h := card_le_card hsub
  have hh := card_union_le (fullNeighbours G v) Z
  rw [r35c_neighboursIn_card]
  change (4:ℤ) ≤ ((fullNeighbours G v).card:ℤ) + Z.card
  omega

theorem r46c_no_five_all_full_margin (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅) {v : V} (hv : G.degree v = 4)
    (hf : (fullNeighbours G v).card = 4) :
    1 ≤ clmzCharge G v := by
  have hp := r46c_no_five_all_full_two_private hc hF hv hf
  have hq : (2:ℚ) ≤ (PrivateFourSlots G v).card := by exact_mod_cast hp
  have he := r45c_no_five_four_exact_charge G hc hS hF hv
  rw [hf] at he
  linarith

theorem r46c_two_clean_only_H (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅) (hz : (ActualClean G).card = 2)
    {v : V} (hv : G.degree v = 4) :
    (fullNeighbours G v).card = 2 ∧ (PrivateFourSlots G v).card = 2 := by
  rcases r45c_two_clean_no_five_quartics G hc hS hF hz hv with h | h
  · exact h
  · have hp := r46c_no_five_all_full_two_private hc hF hv h.1
    omega

theorem r46c_H_forces_two_clean (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {v : V} (hv : G.degree v = 4) (hf : (fullNeighbours G v).card = 2) :
    (ActualClean G).card = 2 := by
  classical
  obtain ⟨s,hs,hsF⟩ := exists_mem_notMem_of_card_lt_card
    (show (fullNeighbours G v).card < (G.neighborFinset v).card by
      rw [SimpleGraph.card_neighborFinset_eq_degree,hv,hf]; decide)
  have e := (G.mem_neighborFinset v s).1 hs
  have hsum := critical_adj_degree_sum G hc e
  have hmax := hc.max_degree_le s
  have hn5 : G.degree s ≠ 5 := fun h => r44c_no_tight45 G hc hS hv h e
  have hn7 : G.degree s ≠ 7 := fun h => hsF ((mem_fullNeighbours G v s).2 ⟨e,h⟩)
  have hs6 : G.degree s = 6 := by omega
  have h := r46c_six_four_clean_lower G hc hv hs6 e
  rw [hf,r35c_neighboursIn_card] at h
  have hle : ((ActualClean G).filter (G.Adj s)).card ≤ (ActualClean G).card := card_filter_le _ _
  have hz := r43c_ordinary_clean_le_two G hc hS
  omega

/-- Every no-five, two-six owner forces the entire quartic population
into the H type, with no other four signature surviving. -/
theorem r46c_no_five_H_terminal (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅) (hH : (TwoSixQuartics G).Nonempty) :
    (ActualClean G).card = 2 ∧ TwoSixQuartics G = degreeClass G 4 := by
  obtain ⟨v,hv⟩ := hH
  obtain ⟨hv4,hf⟩ := mem_filter.mp hv
  have hz := r46c_H_forces_two_clean G hc hS ((mem_degreeClass G v 4).1 hv4) hf
  refine ⟨hz,?_⟩
  apply Subset.antisymm (filter_subset _ _)
  intro w hw
  exact mem_filter.mpr ⟨hw,(r46c_two_clean_only_H G hc hS hF hz ((mem_degreeClass G w 4).1 hw)).1⟩

end Main7A2
#print axioms Main7A2.r46c_six_four_clean_lower
#print axioms Main7A2.r46c_no_five_all_full_margin
#print axioms Main7A2.r46c_two_clean_only_H
#print axioms Main7A2.r46c_H_forces_two_clean
#print axioms Main7A2.r46c_no_five_H_terminal
