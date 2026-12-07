import Main7A2.R70CSevenShoreMultiple
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {M : G.Subgraph} [DecidableRel (G.deleteEdges M.edgeSet).Adj]

/-- A perfect matching excludes every dense complement of a nonempty
shore of at most seven vertices. -/
theorem r70c_perfect_small_shore_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hm : M.IsPerfectMatching) {B : Finset V} (hne : B.Nonempty) (hB : B.card ≤ 7)
    (hdense : 3 ≤ inducedExcess (G.deleteEdges M.edgeSet) 5 (univ \ B)) : False := by
  classical
  have hcover (v : V) : v ∈ M.verts := by
    obtain ⟨w,e,_⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hm v
    exact M.edge_vert e
  have hu : (univ.filter (fun v : V => v ∉ M.verts)).card=0 := by simp [hcover]
  have hnear : (univ.filter (fun v : V => v ∉ M.verts)).card ≤ 1 := by omega
  by_cases h6 : B.card ≤ 6
  · exact r69c_small_shore_impossible hc hS hmin hm.1 (fun v _ => hcover v) hnear hne h6 hdense
  have h7 : B.card=7 := by omega
  by_cases hq : (B.filter (fun v => G.degree v=7)).card=0
  · apply r69c_no_full_shore_impossible hc hS hmin hm.1 (fun v _ => hcover v) hnear hne hdense
    intro v hv h7
    have h : v ∈ B.filter (fun v => G.degree v=7) := mem_filter.mpr ⟨hv,h7⟩
    rw [card_eq_zero.mp hq] at h
    simp at h
  by_cases hq1 : (B.filter (fun v => G.degree v=7)).card=1
  · exact r70c_seven_shore_one_full hc hS hmin hm h7 hdense hq1
  · exact r70c_seven_shore_multiple_full hc hS hmin hm h7 hdense (by omega)

/-- No actual dense six-kernel can survive a perfect matching when n<=14.
Only its numerical density inequality is used. -/
theorem r70c_small_perfect_kernel_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hm : M.IsPerfectMatching) (hn : Fintype.card V ≤ 14)
    {F : SimpleGraph V} [DecidableRel F.Adj]
    (hFH : F ≤ G.deleteEdges M.edgeSet) (hF : EdgeMinimalObstruction F 6)
    (hdense : 3 ≤ inducedExcess F 5 (supportVertices F)) : False := by
  classical
  let H := G.deleteEdges M.edgeSet
  let U := supportVertices F
  let B := univ \ U
  have hcap (v : V) : H.degree v ≤ 6 := by
    have h := degree_deletePerfectMatching hm v
    have hc' := hc.max_degree_le v
    change H.degree v+1=G.degree v at h
    omega
  have hFcap (v : V) : F.degree v ≤ 6 :=
    (SimpleGraph.degree_le_of_le hFH).trans (hcap v)
  have hu := r69c_kernel_support_seven hF hFcap
  change 7 ≤ U.card at hu
  have hB := card_sdiff_add_card_eq_card (subset_univ U)
  change B.card+U.card=univ.card at hB
  rw [card_univ] at hB
  have hsmall : B.card ≤ 7 := by omega
  have hcomp : univ \ B=U := by ext v; simp [B]
  have hd := hdense.trans (SixSupport.induced_mono H hFH U)
  change 3 ≤ inducedExcess H 5 U at hd
  by_cases he : B=∅
  · rw [he,sdiff_empty] at hcomp
    rw [← hcomp] at hd
    have hh := inducedExcess_deletePerfectMatching_eq_defect hm
    change inducedExcess H 5 univ=defectSum G at hh
    omega
  · apply r70c_perfect_small_shore_impossible hc hS hmin hm (nonempty_iff_ne_empty.mpr he) hsmall
    rw [hcomp]
    exact hd

theorem r70c_small_even_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hn : Fintype.card V ≤ 14) (heven : Even (Fintype.card V))
    (density : SixSupport.KernelDensity V) : False := by
  classical
  obtain ⟨M,hm⟩ := r68c_min_five_even_matching hc hS hmin heven
  let H := G.deleteEdges M.edgeSet
  letI : DecidableRel H.Adj := Classical.decRel _
  obtain ⟨F,hFH,hF⟩ := exists_obstruction_deleteMatching hm.1 hc.no_seven_colour
  letI : DecidableRel F.Adj := Classical.decRel _
  have hcap (v : V) : H.degree v ≤ 6 := by
    have h := degree_deletePerfectMatching hm v
    have hc' := hc.max_degree_le v
    change H.degree v+1=G.degree v at h
    omega
  have hd := SixSupport.kernel_support_density H density hcap hFH hF
  exact r70c_small_perfect_kernel_impossible hc hS hmin hm hn hFH hF hd

/-- The entire even minimum-five branch, with only the external LMZ
density theorem as a mathematical input. -/
theorem r70c_min_five_even_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (heven : Even (Fintype.card V))
    (density : ∀ (F : SimpleGraph V), ∀ [Fintype F.support],
      SmallSixCriticalDensity F.support 10) (allDensity : SixSupport.KernelDensity V) : False := by
  classical
  rcases r68c_min_five_dichotomy hc hS hmin with hn | ⟨h6,hind⟩
  · exact r70c_small_even_impossible hc hS hmin hn heven allDensity
  · have h6' : ∀ v, G.degree v ≠ 6 := by
      intro v hv
      have hmem := (mem_degreeClass G v 6).2 hv
      rw [card_eq_zero.mp h6] at hmem
      simp at hmem
    exact r57c_independent_no_six_contradiction hc hS hmin h6' hind density

end Main7A2
#print axioms Main7A2.r70c_perfect_small_shore_impossible
#print axioms Main7A2.r70c_small_perfect_kernel_impossible
#print axioms Main7A2.r70c_small_even_impossible
#print axioms Main7A2.r70c_min_five_even_impossible
