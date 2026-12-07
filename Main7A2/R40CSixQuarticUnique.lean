import Main7A2.R40CReservedSixSlots
open Main7 Finset Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A second nonfull quartic leaf at a six-end root has the
common stem. Every full neighbour consequently avoids remote low
vertices other than the first quartic root. -/
theorem r40c_six_second_quartic_good (hc : SevenCritical G)
    {x y s : V} (R : SixFourRoot G x y)
    (hs : G.degree s = 4) (hsx : s ≠ x) (eys : G.Adj y s) :
    ∀ w ∈ fullNeighbours G y, lowHits G w ⊆ {x} := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.edge
  obtain ⟨c,hcR⟩ := R.common_singleton hc φ
  have hC : c ∈ commonPresent φ := by rw [hcR]; simp
  have l := (fanRoot_adj_of_ne eys.symm hsx eys.ne.symm).symm
  have hl : φ.colour l = c := by
    by_contra h
    have h' := R.retained_leaf_degree_ge_six hc hsx φ hC l h
    omega
  intro w hw z hz
  obtain ⟨eyw,hw7⟩ := (mem_fullNeighbours G y w).1 hw
  have hxw : x ≠ w := by intro h; have hh := R.dx; rw [h,hw7] at hh; omega
  have hsw : s ≠ w := by intro h; rw [h,hw7] at hs; omega
  have f := (fanRoot_adj_of_ne eyw.symm hxw.symm eyw.ne.symm).symm
  have hf : φ.colour f ≠ c := fun h => φ.proper l f hsw (hl.trans h.symm)
  rw [mem_singleton]
  by_contra hzx
  obtain ⟨ewz,hz5⟩ := (mem_lowHits G w z).1 hz
  have hyz : y ≠ z := by intro h; rw [← h,R.dy] at hz5; omega
  have g := fanRoot_adj_of_ne ewz hxw.symm eyw.ne.symm
  exact R.common_nonfull_leaf_no_low_leg hc (by omega : G.degree s ≤ 6) hsx
    hxw (fun h => hzx h.symm) hyz hz5 φ hC l hl f g hf eyw.ne.symm

/-- Two distinct quartics cannot share a six neighbour in the
two-clean terminal; in fact all four mandatory full neighbours
of such a six vertex would be clean. -/
theorem r40c_six_no_two_quartics (hc : SevenCritical G)
    (hz : (ActualClean G).card = 2)
    {v u s : V} (hv : G.degree v = 4) (hu : G.degree u = 4)
    (hs : G.degree s = 6) (hvu : v ≠ u)
    (evs : G.Adj v s) (eus : G.Adj u s) : False := by
  classical
  let R : SixFourRoot G v s := ⟨evs,hv,hs⟩
  let R' : SixFourRoot G u s := ⟨eus,hu,hs⟩
  have hvlow := r40c_six_second_quartic_good hc R hu hvu.symm eus.symm
  have hulow := r40c_six_second_quartic_good hc R' hv hvu evs.symm
  have hsub : fullNeighbours G s ⊆ ActualClean G := by
    intro w hw
    have hw7 := ((mem_fullNeighbours G s w).1 hw).2
    have hL : lowHits G w = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hv' := mem_singleton.mp (hvlow w hw hz)
      have hu' := mem_singleton.mp (hulow w hw hz)
      exact hvu (hv'.symm.trans hu')
    exact mem_filter.mpr ⟨mem_univ _,hw7,by rw [hL,card_empty]⟩
  have hle := card_le_card hsub
  have hval := hc.vizing_adjacency evs.symm
  let F := (G.neighborFinset s).filter (fun w => G.degree w = 7 ∧ w ≠ v)
  change 8 ≤ G.degree v + F.card at hval
  have hF : F ⊆ fullNeighbours G s := by
    intro w hw
    obtain ⟨hm,hw7,_⟩ := mem_filter.mp hw
    exact (mem_fullNeighbours G s w).2 ⟨(G.mem_neighborFinset s w).1 hm,hw7⟩
  have hFcard := card_le_card hF
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r40c_six_second_quartic_good
#print axioms Main7A2.AuditSpecial.r40c_six_no_two_quartics
