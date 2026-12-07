import Main7.EdgeRecovery
import Mathlib.Tactic

open Main7

namespace Main7A2

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- A2 Restoring from interchangeable parents: an actual adjacency-preserving
permutation transports the entire proper edge-colouring, not just its
multiset of missing colours. -/
def transportColouring (φ : ProperEdgeColouring G k) (σ : V ≃ V)
    (hσ : ∀ v w, G.Adj (σ v) (σ w) ↔ G.Adj v w) :
    ProperEdgeColouring G k where
  colour := fun {v w} h => φ.colour ((hσ v w).2 h)
  symmetric := by
    intro v w h
    exact φ.symmetric ((hσ v w).2 h)
  proper := by
    intro v w z h e hne
    exact φ.proper ((hσ v w).2 h) ((hσ v z).2 e)
      (fun he => hne (σ.injective he))

/-- Transporting a true colouring carries the missing set of each actual
vertex exactly to that of its image. -/
theorem transportColouring_missing (φ : ProperEdgeColouring G k) (σ : V ≃ V)
    (hσ : ∀ v w, G.Adj (σ v) (σ w) ↔ G.Adj v w) (v : V) (c : Fin k) :
    (transportColouring φ σ hσ).Missing v c ↔ φ.Missing (σ v) c := by
  constructor
  · intro hm w hw
    have e : G.Adj v (σ.symm w) := (hσ v (σ.symm w)).1
      (by simpa only [Equiv.apply_symm_apply] using hw)
    have he := hm e
    change φ.colour ((hσ v (σ.symm w)).2 e) ≠ c at he
    simpa only [Equiv.apply_symm_apply] using he
  · intro hm w hw
    exact hm ((hσ v w).2 hw)

/-- A2 physical restoration: remove all terminal-incident edges, permute
the retained colouring if necessary, and restore each leg with its parent's
assigned missing colour. The cut is a union of stars with disjoint parents.
The two-leg condition is expressed as distinct colours for distinct
terminal neighbours (and permits the general star case). -/
theorem restore_terminal_stars {D : Set (Sym2 V)}
    (φ : ProperEdgeColouring (G.deleteEdges D) k) (T : Set V) (c : V → Fin k)
    (cross : ∀ {v w}, (G.deleteEdges Dᶜ).Adj v w →
      (v ∈ T ∧ w ∉ T) ∨ (v ∉ T ∧ w ∈ T))
    (isolated : ∀ {v}, v ∈ T → ∀ {w}, ¬ (G.deleteEdges D).Adj v w)
    (oneParent : ∀ {v w z}, v ∉ T → (G.deleteEdges Dᶜ).Adj v w →
      (G.deleteEdges Dᶜ).Adj v z → w = z)
    (distinctAtTerminal : ∀ {v w z}, v ∈ T → (G.deleteEdges Dᶜ).Adj v w →
      (G.deleteEdges Dᶜ).Adj v z → w ≠ z → c w ≠ c z)
    (missingParent : ∀ {v w}, v ∉ T → (G.deleteEdges Dᶜ).Adj v w →
      φ.Missing v (c v)) : HasKColouring G k := by
  classical
  let χ : ProperEdgeColouring (G.deleteEdges Dᶜ) k :=
    { colour := fun {v w} _ => if v ∈ T then c w else c v
      symmetric := by
        intro v w h
        rcases cross h with ⟨hv, hw⟩ | ⟨hv, hw⟩ <;> simp [hv, hw]
      proper := by
        intro v w z hw hz hne
        by_cases hv : v ∈ T
        · simpa only [if_pos hv] using distinctAtTerminal hv hw hz hne
        · exact False.elim (hne (oneParent hv hw hz)) }
  refine ⟨φ.restoreEdges χ ?_⟩
  intro v w hw
  by_cases hv : v ∈ T
  · intro z hz
    exact False.elim (isolated hv hz)
  · simpa only [χ, if_neg hv] using missingParent hv hw

/-- Four actual assigned colours, with no triple equal, always admit one
of the three partitions into two unequal pairs. -/
theorem four_colour_pairing {C : Type*} (a b c d : C)
    (h1 : ¬ (a = b ∧ a = c)) (h2 : ¬ (a = b ∧ a = d))
    (h3 : ¬ (a = c ∧ a = d)) (h4 : ¬ (b = c ∧ b = d)) :
    (a ≠ b ∧ c ≠ d) ∨ (a ≠ c ∧ b ≠ d) ∨ (a ≠ d ∧ b ≠ c) := by
  classical
  by_cases hab : a = b
  · have hac : a ≠ c := fun h => h1 ⟨hab,h⟩
    have hbd : b ≠ d := fun h => h2 ⟨hab,hab.trans h⟩
    exact Or.inr (Or.inl ⟨hac,hbd⟩)
  · by_cases hcd : c = d
    · have hac : a ≠ c := fun h => h3 ⟨h,h.trans hcd⟩
      have hbd : b ≠ d := fun h => h4 ⟨h.trans hcd.symm,h⟩
      exact Or.inr (Or.inl ⟨hac,hbd⟩)
    · exact Or.inl ⟨hab,hcd⟩

end Main7A2
