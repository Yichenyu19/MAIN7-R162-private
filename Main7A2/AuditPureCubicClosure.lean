import Main7A2.AuditPureCubicParity

open Finset
open scoped BigOperators
open Main7 Main7.ProperEdgeColouring

namespace Main7A2.AuditParity

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Handshaking: if all degrees are odd, the order is even.
No colouring or criticality hypothesis is needed. -/
theorem even_order_of_odd_degrees
    (h : ∀ v : V, G.degree v % 2 = 1) :
    Fintype.card V % 2 = 0 := by
  classical
  have hp (v : V) : G.degree v = 2 * (G.degree v / 2) + 1 := by
    have hv := h v
    omega
  have hs : (∑ v : V, G.degree v) =
      2 * (∑ v : V, G.degree v / 2) + Fintype.card V := by
    calc
      _ = ∑ v : V, (2 * (G.degree v / 2) + 1) :=
        Finset.sum_congr rfl (fun v _ => hp v)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  have he := G.sum_degrees_eq_twice_card_edges
  omega

/-- Handshaking: if precisely one vertex has even degree, the order is odd. -/
theorem odd_order_of_one_even_degree (w : V)
    (hw : G.degree w % 2 = 0)
    (h : ∀ v : V, v ≠ w → G.degree v % 2 = 1) :
    Fintype.card V % 2 = 1 := by
  classical
  have hp (v : V) : G.degree v + (if v = w then 1 else 0 : ℕ) =
      2 * (G.degree v / 2) + 1 := by
    by_cases hv : v = w
    · subst v
      rw [if_pos (show w = w from rfl)]
      have hdiv := Nat.mod_add_div (G.degree w) 2
      omega
    · have h' := h v hv
      simp only [if_neg hv]
      omega
  have hs : (∑ v : V, (G.degree v + (if v = w then 1 else 0 : ℕ))) =
      ∑ v : V, (2 * (G.degree v / 2) + 1) :=
    Finset.sum_congr rfl (fun v _ => hp v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  simp at hs
  have he := G.sum_degrees_eq_twice_card_edges
  omega

/-- A cubic with at most two other possible nonfull vertices
has a full neighbour. This uses actual adjacency and simplicity. -/
theorem full_neighbor_of_two_exceptions {x : V} (E : Finset V)
    (hx : G.degree x = 3) (hE : E.card ≤ 2)
    (hf : ∀ v, v ≠ x → v ∉ E → G.degree v = 7) :
    ∃ y, G.Adj x y ∧ G.degree y = 7 := by
  classical
  by_contra! hn
  have hsub : G.neighborFinset x ⊆ E := by
    intro v hv
    have ha := (G.mem_neighborFinset x v).mp hv
    by_contra hm
    exact hn v ha (hf v ha.ne.symm hm)
  have hc := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree, hx] at hc
  omega

/-- The even-order terminal does not require an externally selected
root edge or an order-parity hypothesis. -/
theorem no_two_cubics_rest_full (hG : SevenCritical G) {x u : V}
    (hxu : x ≠ u) (hx : G.degree x = 3) (hu : G.degree u = 3)
    (full : ∀ v, v ≠ x → v ≠ u → G.degree v = 7) : False := by
  have he : Fintype.card V % 2 = 0 := even_order_of_odd_degrees (G := G) (by
    intro v
    by_cases hvx : v = x
    · subst v
      simp [hx]
    · by_cases hvu : v = u
      · subst v
        simp [hu]
      · simp [full v hvx hvu])
  obtain ⟨y, hxy, hy⟩ := full_neighbor_of_two_exceptions ({u} : Finset V) hx
    (by simp) (by
      intro v hv h
      exact full v hv (by simpa using h))
  have hyu : y ≠ u := by
    intro h
    subst y
    omega
  exact pure_cubic_even hG hxy hxu hyu hx hy hu full he

/-- The odd-order terminal likewise needs no selected root or order input. -/
theorem no_two_cubics_one_six_rest_full (hG : SevenCritical G) {x u w : V}
    (hxu : x ≠ u) (hx : G.degree x = 3) (hu : G.degree u = 3)
    (hw : G.degree w = 6)
    (full : ∀ v, v ≠ x → v ≠ u → v ≠ w → G.degree v = 7) : False := by
  have hxw : x ≠ w := by
    intro h
    subst w
    omega
  have huw : u ≠ w := by
    intro h
    subst w
    omega
  have he : Fintype.card V % 2 = 1 := odd_order_of_one_even_degree w (G := G)
    (by simp [hw]) (by
      intro v hvw
      by_cases hvx : v = x
      · subst v
        simp [hx]
      · by_cases hvu : v = u
        · subst v
          simp [hu]
        · simp [full v hvx hvu hvw])
  obtain ⟨y, hxy, hy⟩ := full_neighbor_of_two_exceptions ({u,w} : Finset V) hx
    (by simp [huw]) (by
      intro v hv h
      have hn : v ≠ u ∧ v ≠ w := by simpa using h
      exact full v hv hn.1 hn.2)
  have hyu : y ≠ u := by
    intro h
    subst y
    omega
  have hyw : y ≠ w := by
    intro h
    subst y
    omega
  exact pure_cubic_odd hG hxy hxu hyu hxw hyw hx hy hu hw full he

/-- The structural conclusion of A2's no_five_pure_cubic_parity.tex
suffices by itself: exactly two cubics, at most one six, all others full.
The charge/receiver argument producing this structure is separate. -/
theorem pure_cubic_structure_impossible (hG : SevenCritical G) {x u : V}
    (hxu : x ≠ u) (hx : G.degree x = 3) (hu : G.degree u = 3)
    (shape : (∀ v, v ≠ x → v ≠ u → G.degree v = 7) ∨
      ∃ w, G.degree w = 6 ∧
        ∀ v, v ≠ x → v ≠ u → v ≠ w → G.degree v = 7) : False := by
  rcases shape with h | ⟨w,hw,h⟩
  · exact no_two_cubics_rest_full hG hxu hx hu h
  · exact no_two_cubics_one_six_rest_full hG hxu hx hu hw h

end Main7A2.AuditParity

#print axioms Main7A2.AuditParity.even_order_of_odd_degrees
#print axioms Main7A2.AuditParity.odd_order_of_one_even_degree
#print axioms Main7A2.AuditParity.full_neighbor_of_two_exceptions
#print axioms Main7A2.AuditParity.no_two_cubics_rest_full
#print axioms Main7A2.AuditParity.no_two_cubics_one_six_rest_full
#print axioms Main7A2.AuditParity.pure_cubic_structure_impossible
