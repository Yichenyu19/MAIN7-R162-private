import Main7A2.CrossGroupMixedActualCapacityLight
import Main7A2.CrossGroupRetainedDegreeLight
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.CrossGroupMixed
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {M : G.Subgraph} [DecidableRel (G.deleteEdges M.edgeSet).Adj]

/-- Actual R92 full-high capacity follows from the original low-owner
geometry and matching coverage. No assumption of six-criticality. -/
theorem capacity_from_original (hc : SevenCritical G) (hm : M.IsMatching)
    (E : Finset V) (hE : ∀ v∈E, G.degree v=6)
    (hMV : M.verts=(↑(univ\E) : Set V)) (hmin : ∀ v, 4≤G.degree v)
    (x : V) (hx : G.degree x=5) (hfive : ∀ v, G.degree v=5 → v=x)
    (hquartic : (univ.filter (fun v : V => G.degree v=4)).card≤3)
    (hfull : ∀ a, G.degree a≤5 → ∀ q, G.Adj a q → G.degree q=7)
    (hcap : ∀ q, G.degree q=7 →
      ((univ.filter (fun v : V => G.degree v≤5)).filter (G.Adj q)).card≤2)
    (hshare : ∀ a, G.degree a=4 → ((G.neighborFinset a).filter
      (fun q => ∃ b : V, G.degree b=4 ∧ b≠a ∧ G.Adj b q)).card≤2) :
    let H := G.deleteEdges M.edgeSet
    ∀ X : Finset V, Disjoint X (univ.filter (fun v : V => H.degree v=6)) →
      (∑ v∈X,(5-(H.degree v:ℤ))) ≤
        (((univ.filter (fun v : V => H.degree v=6)).filter
          (fun q => ∃ v∈X, H.Adj q v)).card:ℤ) := by
  classical
  dsimp only
  let H := G.deleteEdges M.edgeSet
  have hcls (v : V) := retained_classes_light hc hm E hE hMV hmin v
  have hdeg (v : V) : 3≤H.degree v ∧ H.degree v≤6 := (hcls v).1
  have hx4 : H.degree x=4 := (hcls x).2.2.1.mpr hx
  have h4 (v : V) (hv : H.degree v=4) : v=x := hfive v ((hcls v).2.2.1.mp hv)
  have h3 : (univ.filter (fun v : V => H.degree v=3)).card≤3 := by
    have he : univ.filter (fun v : V => H.degree v=3)=
        univ.filter (fun v : V => G.degree v=4) := by
      ext v
      simp only [mem_filter,mem_univ,true_and]
      exact (hcls v).2.1
    rw [he]
    exact hquartic
  have hlow (v : V) (hv : H.degree v≤4) : G.degree v≤5 := by
    have hd := hdeg v
    by_cases h : H.degree v=3
    · have hh := (hcls v).2.1.mp h
      omega
    · have h' : H.degree v=4 := by omega
      have hh := (hcls v).2.2.1.mp h'
      omega
  have hleg (v : V) (hv : H.degree v≤4) (q : V) (e : H.Adj v q) : H.degree q=6 :=
    (hcls q).2.2.2.mpr (Or.inl (hfull v (hlow v hv) q (SimpleGraph.deleteEdges_adj.mp e).1))
  have hrow (q : V) (hq : H.degree q=6) :
      ((univ.filter (fun v : V => H.degree v≤4)).filter (H.Adj q)).card≤2 := by
    let A := (univ.filter (fun v : V => H.degree v≤4)).filter (H.Adj q)
    change A.card≤2
    by_cases hA : A.Nonempty
    · obtain ⟨v,hv⟩ := hA
      have hv4 := (mem_filter.mp (mem_filter.mp hv).1).2
      have e := (mem_filter.mp hv).2
      have hq7 := hfull v (hlow v hv4) q (SimpleGraph.deleteEdges_adj.mp e.symm).1
      have hs : A⊆(univ.filter (fun v : V => G.degree v≤5)).filter (G.Adj q) := by
        intro a ha
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          hlow a (mem_filter.mp (mem_filter.mp ha).1).2⟩,
          (SimpleGraph.deleteEdges_adj.mp (mem_filter.mp ha).2).1⟩
      exact (card_le_card hs).trans (hcap q hq7)
    · have he := not_nonempty_iff_eq_empty.mp hA
      simp [he]
  have hp := actual_retained_private_light hc hm E hE hMV hmin hfull hshare
  exact actual_capacity_light H x hx4 hdeg h4 h3 hleg hrow hp

end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.capacity_from_original
