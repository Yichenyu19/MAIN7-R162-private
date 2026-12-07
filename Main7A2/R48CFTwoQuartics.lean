import Main7A2.R48CFPopulation
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem r48c_F_full_cover (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅) (hZ : ActualClean G = ∅)
    (hg : degreeClass G 3 = ∅) {w : V} (hw : G.degree w = 7) :
    ∃ v ∈ degreeClass G 4, w ∈ fullNeighbours G v := by
  classical
  have hn : (lowHits G w).card ≠ 0 := by
    intro h
    have hmem : w ∈ ActualClean G := mem_filter.mpr ⟨mem_univ _,hw,h⟩
    rw [hZ] at hmem
    simp at hmem
  obtain ⟨v,hv⟩ := card_ne_zero.mp hn
  obtain ⟨e,hv5⟩ := (mem_lowHits G w v).1 hv
  have hmin := (r43c_ordinary_gateway G hc hS).2.2.2.1 v
  have hn3 : G.degree v ≠ 3 := by
    intro h
    have hm := (mem_degreeClass G v 3).2 h
    rw [hg] at hm
    simp at hm
  have hn5 : G.degree v ≠ 5 := by
    intro h
    have hm : v ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [hF] at hm
    simp at hm
  have hv4 : G.degree v = 4 := by omega
  exact ⟨v,(mem_degreeClass G v 4).2 hv4,(mem_fullNeighbours G v w).2 ⟨e.symm,hw⟩⟩

theorem r48c_F_two_quartics (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅)
    (hall : ∀ v, G.degree v = 4 → (fullNeighbours G v).card = 4) :
    (degreeClass G 4).card = 2 := by
  classical
  obtain ⟨hq1,hq2,hZ,hg⟩ := r48c_F_terminal G hc hS hF hall
  by_contra hn
  have hq : (degreeClass G 4).card = 1 := by omega
  obtain ⟨v,hv⟩ := card_eq_one.mp hq
  have hv4 : G.degree v = 4 := (mem_degreeClass G v 4).1 (by rw [hv]; simp)
  have hf := hall v hv4
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (fullNeighbours G v).card by omega)
  obtain ⟨evw,hw7⟩ := (mem_fullNeighbours G v w).1 hw
  have hsub : fullNeighbours G w ⊆ (fullNeighbours G v).erase w := by
    intro a ha
    obtain ⟨ewa,ha7⟩ := (mem_fullNeighbours G w a).1 ha
    obtain ⟨u,hu,haF⟩ := r48c_F_full_cover G hc hS hF hZ hg ha7
    rw [hv,mem_singleton] at hu
    rw [hu] at haF
    exact mem_erase.mpr ⟨ewa.ne.symm,haF⟩
  have hcard := card_le_card hsub
  rw [card_erase_of_mem hw,hf] at hcard
  have hval := hc.vizing_adjacency evw.symm
  let T := (G.neighborFinset w).filter (fun u => G.degree u = 7 ∧ u ≠ v)
  change 8 ≤ G.degree v + T.card at hval
  have hT : T ⊆ fullNeighbours G w := by
    intro u hu
    obtain ⟨huN,hu7,_⟩ := mem_filter.mp hu
    exact (mem_fullNeighbours G w u).2 ⟨(G.mem_neighborFinset w u).1 huN,hu7⟩
  have h := card_le_card hT
  omega

end Main7A2
#print axioms Main7A2.r48c_F_full_cover
#print axioms Main7A2.r48c_F_two_quartics
