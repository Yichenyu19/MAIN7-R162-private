import Main7A2.CollabMatchingRows
import Main7A2.R68CNearSevenClosed
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Collab
open SixSupport AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {J : G.Subgraph}
variable [DecidableRel (G.deleteEdges J.edgeSet).Adj]

def matchedFive (G : SimpleGraph V) [DecidableRel G.Adj] (J : G.Subgraph) : Finset V :=
  (degreeClass G 5).filter (fun v => ∃ w, J.Adj v w)

def exposed (J : G.Subgraph) : Finset V :=
  univ.filter (fun v => ¬ ∃ w, J.Adj v w)

theorem degree_delete_matching_exact (hJ : J.IsMatching) (v : V) :
    ((G.deleteEdges J.edgeSet).degree v:ℤ) =
      (G.degree v:ℤ) - 1 + (if v ∈ exposed J then 1 else 0) := by
  classical
  by_cases h : ∃ w, J.Adj v w
  · obtain ⟨w,e⟩ := h
    have hd := degree_deleteMatching_at hJ e
    have hn : v ∉ exposed J := by
      simp only [exposed,mem_filter,mem_univ,true_and,not_not]
      exact ⟨w,e⟩
    rw [if_neg hn]
    omega
  · have he : (G.deleteEdges J.edgeSet).neighborFinset v = G.neighborFinset v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset,SimpleGraph.deleteEdges_adj,SimpleGraph.Subgraph.mem_edgeSet]
      exact ⟨And.left,fun e => ⟨e,fun ej => h ⟨w,ej⟩⟩⟩
    have hd := congrArg Finset.card he
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at hd
    have hv : v ∈ exposed J := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [if_pos hv]
    omega

theorem matching_excess_exact (hJ : J.IsMatching) :
    inducedExcess (G.deleteEdges J.edgeSet) 5 univ =
      defectSum G + (exposed J).card := by
  classical
  unfold inducedExcess defectSum
  simp only [neighboursIn_univ]
  have he (v : V) :
      ((G.deleteEdges J.edgeSet).degree v:ℤ) - 5 =
      (G.degree v:ℤ) - 6 + (if v ∈ exposed J then 1 else 0) := by
    have hd := degree_delete_matching_exact hJ v
    omega
  rw [sum_congr rfl (fun v _ => he v),sum_add_distrib,← sum_filter]
  simp

theorem matching_degree_row (hc : SevenCritical G) (hmin : ∀ v, 5 ≤ G.degree v)
    (hJ : J.IsMatching) (v : V) :
    (if v ∈ degreeClass G 7 then (1:ℤ) else 0) -
      (if v ∈ matchedFive G J then (1:ℤ) else 0) ≤
      ((G.deleteEdges J.edgeSet).degree v:ℤ) - 5 := by
  classical
  have hd := degree_delete_matching_exact hJ v
  have hlo := hmin v
  have hhi := hc.max_degree_le v
  by_cases h : ∃ w, J.Adj v w
  · have hn : v ∉ exposed J := by simp [exposed,h]
    rw [if_neg hn] at hd
    simp only [matchedFive,mem_filter,mem_degreeClass,h,and_true]
    split_ifs <;> omega
  · have he : v ∈ exposed J := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [if_pos he] at hd
    simp only [matchedFive,mem_filter,mem_degreeClass,h,and_false,if_false]
    split_ifs <;> omega

theorem matched_five_row (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) {v : V} (hv : v ∈ matchedFive G J) :
    neighboursIn (G.deleteEdges J.edgeSet) (matchedFive G J) v ≤ 1 := by
  classical
  rw [r35c_neighboursIn_card]
  have hv5 := (mem_degreeClass G v 5).1 (mem_filter.mp hv).1
  have hcard : ((matchedFive G J).filter ((G.deleteEdges J.edgeSet).Adj v)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have hx5 := (mem_degreeClass G x 5).1 (mem_filter.mp (mem_filter.mp hx).1).1
    have hy5 := (mem_degreeClass G y 5).1 (mem_filter.mp (mem_filter.mp hy).1).1
    exact r63c_five_induced_matching hc hS hmin (r68c_nearGoodFiveFive_proved hc)
      hx5 hv5 hy5 (SimpleGraph.deleteEdges_adj.mp (mem_filter.mp hx).2).1
      (SimpleGraph.deleteEdges_adj.mp (mem_filter.mp hy).2).1
  exact_mod_cast hcard

/-- The original A2 kernel, after deleting an actual matching which
covers all full vertices: if its omitted shore is nonempty, it must
contain an original degree-seven vertex. No five-five good-slot
hypothesis remains, and no abstract retained row assumptions remain. -/
theorem actual_kernel_no_full_omission (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (hJ : J.IsMatching)
    (hcover : ∀ v, G.degree v = 7 → v ∈ J.verts)
    (hu : (exposed J).card ≤ 1) (density : KernelDensity V)
    {F : SimpleGraph V} [DecidableRel F.Adj]
    (hFH : F ≤ G.deleteEdges J.edgeSet) (hF : EdgeMinimalObstruction F 6)
    (hdis : Disjoint (univ \ supportVertices F) (degreeClass G 7)) :
    supportVertices F = univ := by
  classical
  let H := G.deleteEdges J.edgeSet
  let B := univ \ supportVertices F
  let Q := degreeClass G 7
  let T := matchedFive G J
  have hcap : ∀ v, H.degree v ≤ 6 :=
    degree_deleteMatching_le (k := 6) hJ hc.max_degree_le hcover
  have hex : inducedExcess H 5 univ ≤ 2 + (exposed J).card := by
    rw [matching_excess_exact hJ]
    omega
  have hbudget := small_kernel_cut_budget density hcap hFH hF Q T
    (exposed J).card hex (fun v _ => matching_degree_row hc hmin hJ v)
  have hB : univ \ B = supportVertices F := by ext v; simp [B]
  have hb : edgesBetween H B (univ \ B) ≤ ((B.filter (· ∈ T)).card:ℤ) := by
    rw [hB]
    change ((B.filter (· ∈ Q)).card:ℤ) + edgesBetween H B (supportVertices F) +
      (1-(exposed J).card) ≤ ((B.filter (· ∈ T)).card:ℤ) at hbudget
    omega
  have htdeg (v : V) (hv : v ∈ T) : H.degree v = 4 := by
    obtain ⟨hv5,w,ew⟩ := mem_filter.mp hv
    have hd := degree_deleteMatching_at hJ ew
    have hv' := (mem_degreeClass G v 5).1 hv5
    change H.degree v + 1 = G.degree v at hd
    omega
  have he := no_full_omitted_shore hdis hb
    (fun v _ => retained_full_positive hc hJ hmin v) htdeg
    (fun v hv => matched_five_row hc hS hmin hv)
  change B = ∅ at he
  rw [← hB,he]
  simp

end Main7A2.Collab
#print axioms Main7A2.Collab.degree_delete_matching_exact
#print axioms Main7A2.Collab.matching_excess_exact
#print axioms Main7A2.Collab.matching_degree_row
#print axioms Main7A2.Collab.matched_five_row
#print axioms Main7A2.Collab.actual_kernel_no_full_omission
