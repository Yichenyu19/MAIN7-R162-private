import Main7A2.Lean1R143SharedSixContract
import Main7A2.CollabClosedBlockPrivateClosed

open Finset Main7
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Main7A2.Lean0R143

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Full R92 double-six-pair exclusion. Split on whether one of x's
six-neighbours is also adjacent to y. The shared-root case is handled
by the R85 joint restoration contract; the private-root case is handled
by the R119 physical private-pair obstruction. -/
theorem double_six_pair_common_full_card_le_one
    (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y : V} (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hxy : x ≠ y) (hind : ¬ G.Adj x y)
    (h6 : 2 ≤ ((G.neighborFinset x).filter
      (fun a => G.degree a = 6)).card) :
    ((fullNeighbours G x).filter (G.Adj y)).card ≤ 1 := by
  classical
  by_contra hlarge
  have h6pos : 0 < ((G.neighborFinset x).filter
      (fun a => G.degree a = 6)).card := by omega
  obtain ⟨s, hsS⟩ := card_pos.mp h6pos
  obtain ⟨es, ds⟩ := mem_filter.mp hsS
  have exs : G.Adj x s := (G.mem_neighborFinset x s).1 es
  have hys : y ≠ s := by
    intro he
    subst s
    rw [hy] at ds
    omega
  have hcommon_le_two :=
    Main7A2.AuditSpecial.ProtectedRouting.three_high_common_bound
      hc hS exs hx ds hxy.symm hys hind (by omega)
  have hcommon : ((fullNeighbours G x).filter (G.Adj y)).card = 2 := by
    omega
  by_cases hshared : ∃ s, G.degree s = 6 ∧ G.Adj x s ∧ G.Adj y s
  · obtain ⟨s, hs, ex, ey⟩ := hshared
    have hone :=
      Main7A2.Lean1R143.shared_six_common_full_card_le_one
        hc hS hx hy hxy hind hs ex ey
    omega
  · have hn6 : ∀ a, G.degree a = 6 → G.Adj x a → ¬ G.Adj y a := by
      intro a da eax eay
      exact hshared ⟨a, da, eax, eay⟩
    obtain ⟨s, t, P⟩ :=
      Main7A2.AuditSpecial.MarkedBudget.collab_private_pair_from_six
        hc hx hy hxy hind h6 hn6 hcommon
    exact Main7A2.AuditSpecial.MarkedBudget.collab_private_double_six_impossible hc P

end Main7A2.Lean0R143

#print axioms Main7A2.Lean0R143.double_six_pair_common_full_card_le_one
