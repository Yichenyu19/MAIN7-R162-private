import Main7A2.CollabSmallKernelNoFull
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {J : G.Subgraph}
variable [DecidableRel (G.deleteEdges J.edgeSet).Adj]

/-- At most one physical neighbour is lost, also at an exposed vertex. -/
theorem retained_matching_count (hJ : J.IsMatching) (A : Finset V) (v : V) :
    neighboursIn G A v - 1 ≤ neighboursIn (G.deleteEdges J.edgeSet) A v ∧
      neighboursIn (G.deleteEdges J.edgeSet) A v ≤ neighboursIn G A v := by
  classical
  by_cases h : ∃ w, J.Adj v w
  · obtain ⟨w,e⟩ := h
    have he : A.filter ((G.deleteEdges J.edgeSet).Adj v) = (A.filter (G.Adj v)).erase w := by
      ext u
      simp only [mem_filter,mem_erase,SimpleGraph.deleteEdges_adj,SimpleGraph.Subgraph.mem_edgeSet]
      constructor
      · rintro ⟨hu,ev,hno⟩
        exact ⟨fun h => hno (h.symm ▸ e),hu,ev⟩
      · rintro ⟨hne,hu,ev⟩
        exact ⟨hu,ev,fun ej => hne (hJ.eq_of_adj_left ej e)⟩
    rw [r35c_neighboursIn_card,r35c_neighboursIn_card,he]
    by_cases hw : w ∈ A.filter (G.Adj v)
    · have hc := card_erase_add_one hw
      omega
    · rw [erase_eq_of_notMem hw]
      omega
  · have he : A.filter ((G.deleteEdges J.edgeSet).Adj v) = A.filter (G.Adj v) := by
      ext u
      simp only [mem_filter,SimpleGraph.deleteEdges_adj,SimpleGraph.Subgraph.mem_edgeSet]
      exact ⟨fun a => ⟨a.1,a.2.1⟩,fun a => ⟨a.1,a.2,fun e => h ⟨u,e⟩⟩⟩
    rw [r35c_neighboursIn_card,r35c_neighboursIn_card,he]
    omega

theorem retained_full_positive (hc : SevenCritical G) (hJ : J.IsMatching)
    (hmin : ∀ v, 5 ≤ G.degree v) (v : V) :
    1 ≤ neighboursIn (G.deleteEdges J.edgeSet) (degreeClass G 7) v := by
  classical
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (G.neighborFinset v).card by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    have := hmin v
    omega)
  have h := full_count_two G hc ((G.mem_neighborFinset v z).1 hz)
  have hl := (retained_matching_count hJ (degreeClass G 7) v).1
  omega

theorem retained_full_of_five_neighbour (hc : SevenCritical G) (hJ : J.IsMatching)
    {v z : V} (e : G.Adj v z) (hz : G.degree z = 5) :
    2 ≤ neighboursIn (G.deleteEdges J.edgeSet) (degreeClass G 7) v := by
  have h := full_count_val G hc e
  have hl := (retained_matching_count hJ (degreeClass G 7) v).1
  omega

end Main7A2.Collab
#print axioms Main7A2.Collab.retained_matching_count
#print axioms Main7A2.Collab.retained_full_positive
#print axioms Main7A2.Collab.retained_full_of_five_neighbour
