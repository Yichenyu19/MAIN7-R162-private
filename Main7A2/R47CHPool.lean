import Main7A2.R47CNoFivePUnique
open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- The good-neighbour demand saturates the entire available pool. -/
theorem r47c_H_pool_complete (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {v s : V} (hv : G.degree v = 4) (hs : G.degree s = 6)
    (e : G.Adj v s) (hf : (fullNeighbours G v).card = 2) :
    ∀ w ∈ fullNeighbours G v ∪ ActualClean G, G.Adj s w := by
  classical
  let A := (fullNeighbours G s).filter (fun w => lowHits G w ⊆ {v})
  let U := fullNeighbours G v ∪ ActualClean G
  have hA : 4 ≤ A.card := r46c_six_four_four_good hc (show SixFourRoot G v s from ⟨e,hv,hs⟩)
  have hsub : A ⊆ U := by
    intro w hw
    obtain ⟨hwF,hL⟩ := mem_filter.mp hw
    obtain ⟨esw,hw7⟩ := (mem_fullNeighbours G s w).1 hwF
    by_cases h0 : (lowHits G w).card = 0
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hw7,h0⟩)
    obtain ⟨u,hu⟩ := card_ne_zero.mp h0
    have he : u = v := mem_singleton.mp (hL hu)
    subst u
    exact mem_union_left _ ((mem_fullNeighbours G v w).2 ⟨((mem_lowHits G w v).1 hu).1.symm,hw7⟩)
  have hcap := card_union_le (fullNeighbours G v) (ActualClean G)
  have hz := r43c_ordinary_clean_le_two G hc hS
  have hU : U.card ≤ 4 := by change U.card ≤ _ at hcap; omega
  have he := eq_of_subset_of_card_le hsub (by omega)
  intro w hw
  change w ∈ U at hw
  rw [← he] at hw
  exact ((mem_fullNeighbours G s w).1 (mem_filter.mp hw).1).1

/-- The H population is at most three, and in its presence there
are at most three cubic vertices. -/
theorem r47c_H_population (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅) (hH : (TwoSixQuartics G).Nonempty) :
    (ActualClean G).card = 2 ∧ (degreeClass G 4).card ≤ 3 ∧
      (degreeClass G 3).card ≤ 3 ∧
      3*(degreeClass G 3).card + 4*(degreeClass G 4).card ≤ 14 := by
  obtain ⟨hz,he⟩ := r46c_no_five_H_terminal G hc hS hF hH
  have hb := r47c_no_five_clean_joint G hc hS hF
  rw [hz,he] at hb
  have hp := card_pos.mpr hH
  rw [he] at hp
  exact ⟨hz,by omega,by omega,by omega⟩

end Main7A2
#print axioms Main7A2.r47c_H_pool_complete
#print axioms Main7A2.r47c_H_population
