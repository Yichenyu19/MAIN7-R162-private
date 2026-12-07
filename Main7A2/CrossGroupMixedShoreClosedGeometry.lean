import Main7A2.CrossGroupMixedQuarticCover
open Finset Main7
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.CrossGroupMixed
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Actual full-high matching; the internal minimum degree, all Hall
conditions, and the three-quartic cover follow from the two structural
support bounds. -/
theorem actual_full_high_matching_of_support_bounds (hc : SevenCritical G)
    (L R : Finset V) (x : ↥L) (k : ℕ) (hk : k=2 ∨ k=3)
    (hL : L.card=k+1) (hx : G.degree x=5)
    (hfour : ∀ a : ↥L, a≠x → G.degree a=4)
    (hfull : ∀ a : ↥L, ∀ q, G.Adj a q → G.degree q=7)
    (hQ : (univ.filter (fun v : V => G.degree v=7)).card=2*k+3)
    (hR : R⊆univ.filter (fun v : V => G.degree v=7))
    (hRcard : R.card=k+5)
    (hcap : ∀ q∈(univ.filter (fun v : V => G.degree v=7)),
      (univ.filter (fun a : ↥L => G.Adj a q)).card≤2)
    (hbudget : ∀ a : ↥L, a≠x →
      ((G.neighborFinset a)∩((univ.erase x).erase a).biUnion
        (fun b : ↥L => G.neighborFinset b)).card≤2) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts=(↑(L∪R) : Set V) := by
  apply actual_full_high_shore_matching hc L R x k hk hL hx hfour hfull hQ hR hRcard hcap hbudget
  intro hk3 q hq
  let Q := univ.filter (fun v : V => G.degree v=7)
  let N (a : ↥L) := G.neighborFinset a
  have hW : Fintype.card ↥L=4 := by
    have h : L.card=4 := by omega
    simpa using h
  have hQ9 : Q.card=9 := by
    change Q.card=2*k+3 at hQ
    omega
  have hNfour (a : ↥L) (ha : a≠x) : (N a).card=4 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree,hfour a ha]
  have hs (a : ↥L) : N a⊆Q := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,hfull a v ((G.mem_neighborFinset _ _).1 hv)⟩
  have hC (v : V) (hv : v∈Q) :
      (univ.filter (fun a : ↥L => v∈N a)).card≤2 := by
    simpa only [N,SimpleGraph.mem_neighborFinset] using hcap v hv
  obtain ⟨a,ha,haq⟩ := three_quartic_cover Q N x hW hQ9 hNfour hs hC hbudget q (hR hq)
  exact ⟨a,ha,(G.mem_neighborFinset _ _).1 haq⟩
end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.actual_full_high_matching_of_support_bounds
