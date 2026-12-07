import Main7A2.AdjacentPairInitial

open Main7

namespace Main7A2

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}

private theorem two_colour_comm {H : SimpleGraph V}
    (φ : ProperEdgeColouring H k) (s t : Fin k) :
    φ.twoColour s t = φ.twoColour t s := by
  ext v w
  change (∃ h : H.Adj v w, φ.colour h = s ∨ φ.colour h = t) ↔
    (∃ h : H.Adj v w, φ.colour h = t ∨ φ.colour h = s)
  simp only [or_comm]

private theorem endpoint_of_present_missing {H : SimpleGraph V}
    (φ : ProperEdgeColouring H k) {v : V} {s t : Fin k}
    (hs : ¬ φ.Missing v s) (ht : φ.Missing v t) :
    ∃! w, (φ.twoColour s t).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hs
  refine ⟨w,⟨e,Or.inl he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · by_contra h
    exact φ.proper f e h (hf.trans he.symm)
  · exact False.elim (ht f hf)

/-- A swap crossing the parent's missing palette, started at any third
endpoint, avoids both actual parents. This is the protected-move transfer
needed by the length-three path argument. -/
theorem triangle_third_endpoint_separate {x a b z : V}
    (hG : ¬ HasKColouring G k)
    (iso : ∀ φ : ProperEdgeColouring (triangleCore G x a b) k, ∀ c, φ.Missing x c)
    (φ : ProperEdgeColouring (triangleCore G x a b) k)
    (hf : ∃ p q, p ≠ q ∧ MissingPair φ a p q ∧ MissingPair φ b p q)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    {s t : Fin k} (hs : ¬ φ.Missing a s) (ht : φ.Missing a t)
    (hz : (¬ φ.Missing z s ∧ φ.Missing z t) ∨
      (¬ φ.Missing z t ∧ φ.Missing z s)) :
    ¬ (φ.twoColour s t).Reachable z a ∧ ¬ (φ.twoColour s t).Reachable z b := by
  have hlink := triangle_parents_link hG iso φ hf hs ht
  obtain ⟨p,q,_,ha,hb⟩ := hf
  have hb_s : ¬ φ.Missing b s := fun h => hs ((ha s).2 ((hb s).1 h))
  have hb_t : φ.Missing b t := (hb t).2 ((ha t).1 ht)
  have ez : ∃! w, (φ.twoColour s t).Adj z w := by
    rcases hz with h | h
    · exact endpoint_of_present_missing φ h.1 h.2
    · rw [two_colour_comm φ s t]
      exact endpoint_of_present_missing φ h.1 h.2
  have hsep := φ.three_kempe_ends_separate hab haz hbz
    (endpoint_of_present_missing φ hs ht) (endpoint_of_present_missing φ hb_s hb_t)
    ez hlink
  exact ⟨fun h => hsep h.symm,fun h => hsep (hlink.trans h.symm)⟩

/-- Orientation-independent cross-palette swap at a third endpoint preserves
both parents, on the complete physical two-colour graph. -/
theorem triangle_cross_swap_avoids_pair {x a b z : V}
    (hG : ¬ HasKColouring G k)
    (iso : ∀ φ : ProperEdgeColouring (triangleCore G x a b) k, ∀ c, φ.Missing x c)
    (φ : ProperEdgeColouring (triangleCore G x a b) k)
    (hf : ∃ p q, p ≠ q ∧ MissingPair φ a p q ∧ MissingPair φ b p q)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    {c d : Fin k} (hc : ¬ φ.Missing z c) (hd : φ.Missing z d)
    (cross : (¬ φ.Missing a c ∧ φ.Missing a d) ∨
      (φ.Missing a c ∧ ¬ φ.Missing a d)) :
    ¬ (φ.twoColour c d).Reachable z a ∧ ¬ (φ.twoColour c d).Reachable z b := by
  rcases cross with h | h
  · exact triangle_third_endpoint_separate hG iso φ hf hab haz hbz h.1 h.2
      (Or.inl ⟨hc,hd⟩)
  · rw [two_colour_comm φ c d]
    exact triangle_third_endpoint_separate hG iso φ hf hab haz hbz h.2 h.1
      (Or.inr ⟨hc,hd⟩)

/-- The forbidden local state p,e,p, with e missing at the third terminal:
the actual three-edge walk would join a third endpoint to the locked pair. -/
theorem triangle_no_alternating_three_edges {x a b z v w : V}
    (hG : ¬ HasKColouring G k)
    (iso : ∀ φ : ProperEdgeColouring (triangleCore G x a b) k, ∀ c, φ.Missing x c)
    (φ : ProperEdgeColouring (triangleCore G x a b) k)
    (hf : ∃ p q, p ≠ q ∧ MissingPair φ a p q ∧ MissingPair φ b p q)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (e₁ : (triangleCore G x a b).Adj a v)
    (e₂ : (triangleCore G x a b).Adj v w)
    (e₃ : (triangleCore G x a b).Adj w z)
    (s t : Fin k) (h₁ : φ.colour e₁ = s) (h₂ : φ.colour e₂ = t)
    (h₃ : φ.colour e₃ = s) (ht : φ.Missing a t) (hzt : φ.Missing z t) : False := by
  have hs : ¬ φ.Missing a s := fun h => h e₁ h₁
  have hzs : ¬ φ.Missing z s := fun h => h e₃.symm ((φ.symmetric e₃).symm.trans h₃)
  have hsep := triangle_third_endpoint_separate hG iso φ hf hab haz hbz hs ht
    (Or.inl ⟨hzs,hzt⟩)
  have r₁ : (φ.twoColour s t).Adj a v := ⟨e₁,Or.inl h₁⟩
  have r₂ : (φ.twoColour s t).Adj v w := ⟨e₂,Or.inr h₂⟩
  have r₃ : (φ.twoColour s t).Adj w z := ⟨e₃,Or.inl h₃⟩
  exact hsep.1 (r₁.reachable.trans (r₂.reachable.trans r₃.reachable)).symm

end Main7A2
