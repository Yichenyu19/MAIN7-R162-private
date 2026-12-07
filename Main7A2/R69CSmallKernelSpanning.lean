import Main7A2.R69COneFullShore
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {M : G.Subgraph} [DecidableRel (G.deleteEdges M.edgeSet).Adj]

/-- Every actual edge-minimal six-obstruction of maximum degree six
has at least seven nonisolated vertices. -/
theorem r69c_kernel_support_seven {F : SimpleGraph V} [DecidableRel F.Adj]
    (hF : EdgeMinimalObstruction F 6) (hcap : ∀ v, F.degree v ≤ 6) :
    7 ≤ (supportVertices F).card := by
  classical
  obtain ⟨v,hv,w,e⟩ := hF.has_nonisolated_full_vertex hcap
  have hs : insert v (F.neighborFinset v) ⊆ supportVertices F := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact mem_supportVertices.mpr e.left_mem_support
    · exact mem_supportVertices.mpr ((F.mem_neighborFinset v u).1 hu).right_mem_support
  have hc := card_le_card hs
  have hn : v ∉ F.neighborFinset v := fun h => ((F.mem_neighborFinset v v).1 h).ne rfl
  rw [card_insert_of_notMem hn,SimpleGraph.card_neighborFinset_eq_degree,hv] at hc
  omega

/-- Up to thirteen vertices the actual LMZ-dense kernel must be
spanning and contain every retained edge. The only density input is
the explicit inequality for this very kernel. -/
theorem r69c_small_kernel_eq_host (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hm : M.IsMatching) (hcover : ∀ v, G.degree v=7 → v ∈ M.verts)
    (hnear : (univ.filter (fun v : V => v ∉ M.verts)).card ≤ 1)
    (hn : Fintype.card V ≤ 13)
    {F : SimpleGraph V} [DecidableRel F.Adj]
    (hFH : F ≤ G.deleteEdges M.edgeSet) (hF : EdgeMinimalObstruction F 6)
    (hdense : 3 ≤ inducedExcess F 5 (supportVertices F)) :
    F = G.deleteEdges M.edgeSet ∧ supportVertices F = univ ∧
      (univ.filter (fun v : V => v ∉ M.verts)).card=1 := by
  classical
  let H := G.deleteEdges M.edgeSet
  let U := supportVertices F
  let B := univ \ U
  have hcap (v : V) : H.degree v ≤ 6 :=
    degree_deleteMatching_le hm hc.max_degree_le hcover v
  have hFcap (v : V) : F.degree v ≤ 6 :=
    (SimpleGraph.degree_le_of_le hFH).trans (hcap v)
  have hu := r69c_kernel_support_seven hF hFcap
  change 7 ≤ U.card at hu
  have hB := card_sdiff_add_card_eq_card (subset_univ U)
  change B.card+U.card=univ.card at hB
  rw [card_univ] at hB
  have hsmall : B.card ≤ 6 := by omega
  have hcomp : univ \ B=U := by ext v; simp [B]
  have hd := (hdense.trans (SixSupport.induced_mono H hFH U))
  have hUniv : U=univ := by
    by_contra he
    have hne : B.Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro h
      rw [← hcomp,h,sdiff_empty] at he
      exact he rfl
    apply r69c_small_shore_impossible hc hS hmin hm hcover hnear hne hsmall
    rw [hcomp]
    exact hd
  have hex := r69c_matching_excess hm
  change inducedExcess H 5 univ = _ at hex
  change 3 ≤ inducedExcess F 5 U at hdense
  rw [hUniv] at hdense hd
  have hnear1 : (univ.filter (fun v : V => v ∉ M.verts)).card=1 := by omega
  have heq : F=H := by
    by_contra h
    have hlt := SixSupport.induced_strict H (lt_of_le_of_ne hFH h)
    omega
  exact ⟨heq,hUniv,hnear1⟩

/-- The odd minimum-five host is itself an actual six-obstruction
after deleting any near-perfect matching covering the full class.
The outstanding density theorem is explicit. -/
theorem r69c_small_matching_critical (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hm : M.IsMatching) (hcover : ∀ v, G.degree v=7 → v ∈ M.verts)
    (hnear : (univ.filter (fun v : V => v ∉ M.verts)).card ≤ 1)
    (hn : Fintype.card V ≤ 13) (density : SixSupport.KernelDensity V) :
    EdgeMinimalObstruction (G.deleteEdges M.edgeSet) 6 ∧
      (univ.filter (fun v : V => v ∉ M.verts)).card=1 := by
  classical
  let H := G.deleteEdges M.edgeSet
  obtain ⟨F,hFH,hF⟩ := exists_obstruction_deleteMatching hm hc.no_seven_colour
  letI : DecidableRel F.Adj := Classical.decRel _
  have hcap (v : V) : H.degree v ≤ 6 :=
    degree_deleteMatching_le hm hc.max_degree_le hcover v
  have hd := SixSupport.kernel_support_density H density hcap hFH hF
  obtain ⟨he,_,h1⟩ := r69c_small_kernel_eq_host hc hS hmin hm hcover hnear hn hFH hF hd
  exact ⟨he ▸ hF,h1⟩

end Main7A2
#print axioms Main7A2.r69c_kernel_support_seven
#print axioms Main7A2.r69c_small_kernel_eq_host
#print axioms Main7A2.r69c_small_matching_critical
