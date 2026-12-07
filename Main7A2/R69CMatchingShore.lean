import Main7A2.R68CMinFiveUnconditional
import Main7A2.AuditR92MarkedSingleLow
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {M : G.Subgraph} [DecidableRel (G.deleteEdges M.edgeSet).Adj]

/-- The actual matching deletion changes a vertex's degree by precisely
its coverage indicator, including uncovered vertices. -/
theorem r69c_matching_degree (hm : M.IsMatching) (v : V) :
    (G.deleteEdges M.edgeSet).degree v + (if v ∈ M.verts then 1 else 0) = G.degree v := by
  classical
  by_cases hv : v ∈ M.verts
  · obtain ⟨w,e,_⟩ := hm hv
    simpa [hv] using degree_deleteMatching_at hm e
  · have he : (G.deleteEdges M.edgeSet).neighborFinset v = G.neighborFinset v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset,SimpleGraph.deleteEdges_adj,SimpleGraph.Subgraph.mem_edgeSet]
      exact ⟨And.left,fun e => ⟨e,fun h => hv (M.edge_vert h)⟩⟩
    simp only [hv,if_false,add_zero,← SimpleGraph.card_neighborFinset_eq_degree,he]

/-- Loss in any specified physical neighbour set is at most one,
even for a matching which is not perfect. -/
theorem r69c_matching_retained (hm : M.IsMatching) (A : Finset V) (v : V) :
    neighboursIn G A v - 1 ≤ neighboursIn (G.deleteEdges M.edgeSet) A v := by
  classical
  rw [r35c_neighboursIn_card,r35c_neighboursIn_card]
  by_cases hv : v ∈ M.verts
  · obtain ⟨w,e,_⟩ := hm hv
    have he : (A.filter (G.Adj v)).erase w ⊆ A.filter ((G.deleteEdges M.edgeSet).Adj v) := by
      intro u hu
      obtain ⟨hne,huA,ev⟩ := mem_erase.mp hu |>.imp id mem_filter.mp
      exact mem_filter.mpr ⟨huA,SimpleGraph.deleteEdges_adj.mpr ⟨ev,fun h =>
        hne (hm.eq_of_adj_left (SimpleGraph.Subgraph.mem_edgeSet.mp h) e)⟩⟩
    have h := card_le_card he
    have h' := card_erase_add_one (s := A.filter (G.Adj v)) (a := w)
    by_cases hw : w ∈ A.filter (G.Adj v)
    · have hh := h' hw
      omega
    · rw [erase_eq_of_notMem hw] at h
      omega
  · have he : A.filter (G.Adj v) ⊆ A.filter ((G.deleteEdges M.edgeSet).Adj v) := by
      intro u hu
      exact mem_filter.mpr ⟨(mem_filter.mp hu).1,SimpleGraph.deleteEdges_adj.mpr
        ⟨(mem_filter.mp hu).2,fun h => hv (M.edge_vert (SimpleGraph.Subgraph.mem_edgeSet.mp h))⟩⟩
    have h := card_le_card he
    omega

theorem r69c_matching_excess (hm : M.IsMatching) :
    inducedExcess (G.deleteEdges M.edgeSet) 5 univ =
      defectSum G + ((univ.filter (fun v : V => v ∉ M.verts)).card:ℤ) := by
  classical
  unfold inducedExcess defectSum
  simp only [neighboursIn_univ]
  have hp (v : V) :
      ((G.deleteEdges M.edgeSet).degree v:ℤ)-5 =
      (G.degree v:ℤ)-6 + (if v ∉ M.verts then 1 else 0) := by
    have h := r69c_matching_degree hm v
    by_cases hv : v ∈ M.verts <;> simp [hv] at h ⊢ <;> omega
  simp_rw [hp,sum_add_distrib,← sum_filter]
  simp

/-- The exact cut inequality of the fixed A2 minimum-five terminal,
before imposing any bound on the cardinality of the omitted shore. -/
theorem r69c_dense_shore_budget (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hm : M.IsMatching) (hcover : ∀ v, G.degree v=7 → v ∈ M.verts)
    (B : Finset V)
    (hdense : 3 ≤ inducedExcess (G.deleteEdges M.edgeSet) 5 (univ \ B)) :
    let T := B.filter (fun v => G.degree v=5 ∧ v ∈ M.verts)
    let Q := B.filter (fun v => G.degree v=7)
    (Q.card:ℤ) + edgesBetween (G.deleteEdges M.edgeSet) B (univ \ B) + 1
      ≤ (T.card:ℤ) + ((univ.filter (fun v : V => v ∉ M.verts)).card:ℤ) := by
  classical
  dsimp only
  let H := G.deleteEdges M.edgeSet
  let T := B.filter (fun v => G.degree v=5 ∧ v ∈ M.verts)
  let Q := B.filter (fun v => G.degree v=7)
  have hp (v : V) (hv : v ∈ B) :
      (if G.degree v=7 then (1:ℤ) else 0) -
      (if G.degree v=5 ∧ v ∈ M.verts then (1:ℤ) else 0) ≤ (H.degree v:ℤ)-5 := by
    have hh := r69c_matching_degree hm v
    have hlo := hmin v
    have hhi := hc.max_degree_le v
    change H.degree v + _ = _ at hh
    by_cases hv7 : G.degree v=7
    · have h := hcover v hv7
      simp [hv7,h] at hh ⊢
      omega
    · by_cases hv5 : G.degree v=5 <;> by_cases hvm : v ∈ M.verts <;>
        simp [hv7,hv5,hvm] at hh ⊢ <;> omega
  have hs := sum_le_sum (s := B) hp
  rw [sum_sub_distrib,← sum_filter,← sum_filter] at hs
  simp only [sum_const,nsmul_eq_mul,mul_one] at hs
  change (Q.card:ℤ)-(T.card:ℤ) ≤ ∑ v ∈ B, ((H.degree v:ℤ)-5) at hs
  have he := r69c_matching_excess hm
  have ht := inducedExcess_sdiff H 5 B
  change inducedExcess H 5 univ = _ at he
  change 3 ≤ inducedExcess H 5 (univ \ B) at hdense
  unfold cutPayment at ht
  change (Q.card:ℤ) + edgesBetween H B (univ \ B) + 1 ≤
    (T.card:ℤ) + ((univ.filter (fun v : V => v ∉ M.verts)).card:ℤ)
  omega

end Main7A2
#print axioms Main7A2.r69c_matching_degree
#print axioms Main7A2.r69c_matching_retained
#print axioms Main7A2.r69c_matching_excess
#print axioms Main7A2.r69c_dense_shore_budget
