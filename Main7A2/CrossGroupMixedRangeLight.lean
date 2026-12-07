import Main7A2.CrossGroupRetainedDegreeLight
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.CrossGroupMixed
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {M : G.Subgraph} [DecidableRel (G.deleteEdges M.edgeSet).Adj]

/-- Exact excess identity with a named set of uncovered vertices. -/
theorem retained_excess_light (hm : M.IsMatching) (E : Finset V)
    (hMV : M.verts=(↑(univ\E) : Set V)) :
    2*edgeCount (G.deleteEdges M.edgeSet)-5*vertexCount (V:=V) =
      defectSum G+(E.card:ℤ) := by
  classical
  let H := G.deleteEdges M.edgeSet
  have hp (v : V) : (H.degree v:ℤ)-5 =
      (G.degree v:ℤ)-6+(if v∈E then 1 else 0) := by
    have h := retained_degree_light hm v
    rw [hMV] at h
    change H.degree v + _ = G.degree v at h
    by_cases hv : v∈E <;> simp [hv] at h ⊢ <;> omega
  have hs : (∑ v : V, ((H.degree v:ℤ)-5))=defectSum G+(E.card:ℤ) := by
    simp_rw [hp,sum_add_distrib]
    rw [← sum_filter]
    simp [defectSum]
  have he : (∑ v : V, ((H.degree v:ℤ)-5))=
      2*edgeCount H-5*vertexCount (V:=V) := by
    unfold edgeCount vertexCount
    rw [sum_sub_distrib]
    have hd : (∑ v : V, (H.degree v:ℤ))=(2*H.edgeFinset.card:ℤ) := by
      exact_mod_cast H.sum_degrees_eq_twice_card_edges
    rw [hd]
    simp [mul_comm]
  exact he.symm.trans hs

/-- All original seven-vertices and precisely the exposed original
six-vertices comprise the full class of the host. -/
theorem retained_full_class_card_light (hc : SevenCritical G)
    (hm : M.IsMatching) (E : Finset V) (hE : ∀ v∈E, G.degree v=6)
    (hMV : M.verts=(↑(univ\E) : Set V)) (hmin : ∀ v, 4≤G.degree v) :
    (univ.filter (fun v : V => (G.deleteEdges M.edgeSet).degree v=6)).card =
      (univ.filter (fun v : V => G.degree v=7)).card+E.card := by
  classical
  let Q := univ.filter (fun v : V => G.degree v=7)
  have he : univ.filter (fun v : V => (G.deleteEdges M.edgeSet).degree v=6)=Q∪E := by
    ext v
    simp only [Q,mem_filter,mem_univ,true_and,mem_union]
    exact (retained_classes_light hc hm E hE hMV hmin v).2.2.2
  have hd : Disjoint Q E := by
    apply disjoint_left.mpr
    intro v hv he
    have h7 := (mem_filter.mp hv).2
    have h6 := hE v he
    omega
  rw [he,card_union_of_disjoint hd]

/-- The numerical range needed by the bounded density theorem and
the exact even/odd excess are obtained from the actual graph. -/
theorem retained_profile_bounds_light (hc : SevenCritical G)
    (hm : M.IsMatching) (E : Finset V) (hE : ∀ v∈E, G.degree v=6)
    (hMV : M.verts=(↑(univ\E) : Set V)) (hmin : ∀ v, 4≤G.degree v)
    (hEc : E.card≤1) (hS : defectSum G=2) (k w : ℕ)
    (hcases : (k=2 ∧ (w=0 ∨ w=1)) ∨ (k=3 ∧ (w=1 ∨ w=2 ∨ w=5)))
    (hn : Fintype.card V=3*k+4+w)
    (hq : (univ.filter (fun v : V => G.degree v=7)).card=2*k+3) :
    let H := G.deleteEdges M.edgeSet
    Fintype.card V≤18 ∧
      (univ.filter (fun v : V => H.degree v=6)).card≤10 ∧
      (∀ v, H.degree v≤6) ∧
      2*edgeCount H-5*vertexCount (V:=V)=2+(E.card:ℤ) := by
  dsimp only
  have hcount := retained_full_class_card_light hc hm E hE hMV hmin
  have hex := retained_excess_light hm E hMV
  rw [hS] at hex
  refine ⟨?_,?_,fun v => (retained_classes_light hc hm E hE hMV hmin v).1.2,hex⟩
  · rcases hcases with ⟨hk,hw|hw⟩|⟨hk,hw|hw|hw⟩ <;> omega
  · rcases hcases with ⟨hk,hw|hw⟩|⟨hk,hw|hw|hw⟩ <;> omega

end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.retained_excess_light
#print axioms Main7A2.CrossGroupMixed.retained_full_class_card_light
#print axioms Main7A2.CrossGroupMixed.retained_profile_bounds_light
