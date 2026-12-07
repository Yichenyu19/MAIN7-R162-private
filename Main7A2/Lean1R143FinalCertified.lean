import Main7A2.Lean1R143DoubleTriangleTerminal
import Main7A2.Lean1R143FinalTriangleGateway

open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The sharp physical common-neighbour bound in the 4--7--4
root. This is the remaining CLMZ 2.6 instance. -/
theorem full_quartic_common_le_one (hc : SevenCritical G)
    {x y z : V} (e : G.Adj x y) (hx : G.degree x = 7) (hy : G.degree y = 4)
    (exz : G.Adj x z) (hyz : y ≠ z) (hz : G.degree z ≤ 4) :
    (G.neighborFinset x ∩ G.neighborFinset z).card ≤ 1 := by
  classical
  let T := G.neighborFinset x ∩ G.neighborFinset z
  by_contra hn
  change ¬ T.card ≤ 1 at hn
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨v,hv,hvu⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u}:Finset V).card < T.card by simp; omega)
  have huv : u ≠ v := fun h => hvu (by simp [h])
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  have data (w : V) (hw : w ∈ T) :
      ∃ hyw : y ≠ w, (FanRoot G x y).Adj x w ∧ (FanRoot G x y).Adj w z := by
    obtain ⟨hwX,hwZ⟩ := mem_inter.mp hw
    have exw := (G.mem_neighborFinset x w).1 hwX
    have ezw := (G.mem_neighborFinset z w).1 hwZ
    have hyw : y ≠ w := by
      intro h
      subst w
      have hh := critical_adj_degree_sum G hc ezw
      omega
    exact ⟨hyw,(fanRoot_adj_of_ne exw.symm exw.ne.symm hyw.symm).symm,
      fanRoot_adj_of_ne ezw.symm exw.ne.symm hyw.symm⟩
  obtain ⟨hyu,g,j⟩ := data u hu
  obtain ⟨hyv,g',j'⟩ := data v hv
  exact rooted_double_quartic_triangle_impossible hc e hx hy hyz hyu hyv hz huv φ
    (fanRoot_adj_of_ne exz.symm exz.ne.symm hyz.symm).symm g j g' j'

theorem shared_quartic_triangle_bound_proved (hc : SevenCritical G) :
    SharedQuarticTriangleBound G := by
  classical
  intro a b t hab da db ht hl
  obtain ⟨ha,hb⟩ := mem_inter.mp ht
  obtain ⟨eta,dt⟩ := (mem_fullNeighbours G a t).1 ha
  have etb := ((mem_fullNeighbours G b t).1 hb).1
  have hbound (v : V) {k : ℕ} (h : (G.neighborFinset t ∩ G.neighborFinset v).card ≤ k) :
      (fullNeighbours G t ∩ fullNeighbours G v).card ≤ k := by
    apply le_trans (card_le_card _) h
    intro w hw
    obtain ⟨hwt,hwv⟩ := mem_inter.mp hw
    exact mem_inter.mpr ⟨(G.mem_neighborFinset t w).2 ((mem_fullNeighbours G t w).1 hwt).1,
      (G.mem_neighborFinset v w).2 ((mem_fullNeighbours G v w).1 hwv).1⟩
  exact ⟨hbound a (full_quartic_common_le_one hc etb.symm dt db eta.symm hab.symm (by omega)),
    hbound b (full_quartic_common_le_one hc eta.symm dt da etb.symm hab (by omega))⟩

/-- Package 09: the exact singleton branch, now without the
remaining triangle obstruction as a premise. -/
theorem singleton_five_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (x : V) (dx : G.degree x = 5) (hfive : ∀ v, G.degree v = 5 → v = x) : False := by
  obtain ⟨a,b,t,hab,da,db,ht,hl,hh⟩ :=
    Main7A2.Lean0R160.singleton_triangle_obstruction hc hS x dx hfive
  obtain ⟨ha,hb⟩ := shared_quartic_triangle_bound_proved hc a b t hab da db ht hl
  omega

/-- Package 11: the complete actual mixed-domain contradiction. -/
theorem mixed_verified (hc : SevenCritical G) (hS : defectSum G = 2)
    (hA : (FiveVertices G).Nonempty)
    (hmixed : (degreeClass G 3).Nonempty ∨ (degreeClass G 4).Nonempty) : False :=
  mixed_of_shared_quartic_triangle_bound hc (by omega) hA hmixed
    (shared_quartic_triangle_bound_proved hc)

/-- MAIN7: every finite simple seven-edge-critical graph has at
least three times its vertex count plus two edges.
The only mathematical premise is the graph's seven-criticality. -/
theorem main7_verified (hc : SevenCritical G) :
    3 * vertexCount (V := V) + 2 ≤ edgeCount G :=
  main7_of_shared_quartic_triangle_bound hc (shared_quartic_triangle_bound_proved hc)

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.full_quartic_common_le_one
#print axioms Main7A2.Lean1R143.shared_quartic_triangle_bound_proved
#print axioms Main7A2.Lean1R143.singleton_five_impossible
#print axioms Main7A2.Lean1R143.mixed_verified
#print axioms Main7A2.Lean1R143.main7_verified
