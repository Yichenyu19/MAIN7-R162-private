import Main7A2.AuditSpecialSingleEdgeSwitch

open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

namespace Main7A2.AuditTight
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A remote endpoint of degree at most five that presents the
common root colour must use it on its leg. -/
theorem remote_present_arm_colour_le_five (hc : SevenCritical G)
    {x y w z : V} (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hz : G.degree z ≤ 5) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y w) (he : φ.colour e ≠ γ)
    (f : (FanRoot G x y).Adj z w) (hpz : ¬ φ.Missing z γ) :
    φ.colour f = γ := by
  classical
  by_contra hf
  let J := φ.colourMatching γ (G.deleteEdges_le _)
  let H := G.deleteEdges J.edgeSet
  have retained {a b : V} (ed : (FanRoot G x y).Adj a b) (hn : φ.colour ed ≠ γ) :
      H.Adj a b := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(SimpleGraph.deleteEdges_adj.mp ed).1,?_⟩
    intro hm
    obtain ⟨ed',hc'⟩ := SimpleGraph.Subgraph.mem_edgeSet.mp hm
    exact hn hc'
  have eyw := retained e he
  have ezw := retained f hf
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sx,sy,fx,fy⟩ :=
    cubic_full_shave hc hxy hx hy φ γ hpx hpy
  have hwF : F.degree w = 6 := fy w eyw hxw.symm
  have hwH : H.degree w = 6 := by
    have hle : F.degree w ≤ H.degree w := SimpleGraph.degree_le_of_le hFH
    have hu := hcap w
    change H.degree w ≤ 6 at hu
    omega
  have fF : F.Adj z w := (star_of_degree_eq hFH (hwF.trans hwH.symm) ezw.symm).symm
  have hpath := Main7A2.AuditBetaPath.tight_path_degree hF hroot hdx hdy
    hxw hxz hyz (sy w eyw) fF
  have hsub : F ≤ G := hFH.trans (G.deleteEdges_le _)
  obtain ⟨u,eu,hu⟩ := φ.exists_colour_of_not_missing hpz
  have hj : J.Adj z u := ⟨eu,hu⟩
  have hd := degree_deleteMatching_at (φ.colourMatching_isMatching γ (G.deleteEdges_le _)) hj
  change H.degree z + 1 = G.degree z at hd
  have hdeg : F.degree z ≤ H.degree z := SimpleGraph.degree_le_of_le hFH
  omega


end Main7A2.AuditTight

#print axioms Main7A2.AuditTight.remote_present_arm_colour_le_five
