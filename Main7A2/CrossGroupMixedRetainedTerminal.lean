import Main7A2.CrossGroupMixedOddTerminal
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.CrossGroupMixed
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- The actual retained row is the entire neighbourhood whenever the
original owner has only full neighbours. No assumption H6=G7. -/
theorem retained_full_row (hHG : H ≤ G) (v : V)
    (hfull : ∀ q, G.Adj v q → G.degree q=7) :
    (univ.filter (fun q : V => G.degree q=7)).filter (H.Adj v) =
      H.neighborFinset v := by
  ext q
  simp only [mem_filter,mem_univ,true_and,SimpleGraph.mem_neighborFinset]
  exact ⟨And.right,fun h => ⟨hfull q (hHG h),h⟩⟩

/-- A distinct private pair in the retained graph belongs to the
original full class, by the actual original all-high geometry. -/
theorem retained_private_pair (hHG : H ≤ G) {v : V}
    (hfull : ∀ q, G.Adj v q → G.degree q=7)
    {p q : V} (hne : p≠q) (ep : H.Adj v p) (eq : H.Adj v q)
    (hp : ∀ w, H.degree w≤4 → H.Adj p w → w=v)
    (hq : ∀ w, H.degree w≤4 → H.Adj q w → w=v) :
    ∃ P : Finset V, P⊆univ.filter (fun z : V => G.degree z=7) ∧
      P.card=2 ∧ ∀ z∈P, H.Adj v z ∧
        ∀ w, H.degree w≤4 → H.Adj z w → w=v := by
  refine ⟨{p,q},?_,?_,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with he|he
    · subst z
      exact mem_filter.mpr ⟨mem_univ _,hfull p (hHG ep)⟩
    · have he' := mem_singleton.mp he
      subst z
      exact mem_filter.mpr ⟨mem_univ _,hfull q (hHG eq)⟩
  · simp [hne]
  · intro z hz
    rcases mem_insert.mp hz with he|he
    · subst z
      exact ⟨ep,hp⟩
    · have he' := mem_singleton.mp he
      subst z
      exact ⟨eq,hq⟩

/-- R92 full-high terminal for a genuine retained subgraph H of G.
The only colour-critical input here is the explicit private-pair
statement for the original quartics after deletion. -/
theorem retained_full_high_terminal (hHG : H ≤ G) (A : Finset V) (x : V)
    (hx : H.degree x=4) (hA : ∀ v∈A, H.degree v=3)
    (hQ : (univ.filter (fun q : V => G.degree q=7)).card=2*A.card+3)
    (hfull : ∀ v, v∈A ∨ v=x → ∀ q, G.Adj v q → G.degree q=7)
    (hprivate : ∀ v∈A, ∃ p q : V, p≠q ∧ H.Adj v p ∧ H.Adj v q ∧
      (∀ w, H.degree w≤4 → H.Adj p w → w=v) ∧
      (∀ w, H.degree w≤4 → H.Adj q w → w=v)) : False := by
  apply full_high_odd_terminal H A (univ.filter (fun q : V => G.degree q=7)) x hx hA hQ
  · rw [retained_full_row hHG x (hfull x (Or.inr rfl)),
      SimpleGraph.card_neighborFinset_eq_degree,hx]
  · intro v hv
    obtain ⟨p,q,hne,ep,eq,hp,hq⟩ := hprivate v hv
    exact retained_private_pair hHG (hfull v (Or.inl hv)) hne ep eq hp hq

end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.retained_full_row
#print axioms Main7A2.CrossGroupMixed.retained_private_pair
#print axioms Main7A2.CrossGroupMixed.retained_full_high_terminal
