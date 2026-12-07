import Main7A2.R24CTwoTerminalNormalization
import Main7.EdgeRecovery
import Main7.Kernel

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} {G : SimpleGraph V} {k : ℕ} {x y : V}

/-- The boundary of a real patch is its complement in G, not a graph
with duplicated or unidentified physical vertices. -/
theorem patch_boundary_le_root (D : Set (Sym2 V)) (hroot : s(x,y) ∈ D) :
    G.deleteEdges D ≤ FanRoot G x y := by
  intro u v e
  obtain ⟨he,hn⟩ := SimpleGraph.deleteEdges_adj.mp e
  apply fanRoot_adj_iff.mpr
  exact ⟨he,fun h => hn (h.symm ▸ hroot)⟩

/-- The exact available palette of the boundary after deleting an actual
patch: a colour was missing, or occurred on an actual removed spoke. -/
theorem patch_available_iff (D : Set (Sym2 V)) (hroot : s(x,y) ∈ D)
    (φ : ProperEdgeColouring (FanRoot G x y) k) (u : V) (c : Fin k) :
    (φ.restrict (patch_boundary_le_root D hroot)).Missing u c ↔
      φ.Missing u c ∨ ∃ v, ∃ e : (FanRoot G x y).Adj u v,
        s(u,v) ∈ D ∧ φ.colour e = c := by
  classical
  constructor
  · intro h
    by_cases hm : φ.Missing u c
    · exact Or.inl hm
    · obtain ⟨v,e,he⟩ := φ.exists_colour_of_not_missing hm
      refine Or.inr ⟨v,e,?_,he⟩
      by_contra hn
      let f : (G.deleteEdges D).Adj u v :=
        SimpleGraph.deleteEdges_adj.mpr ⟨(fanRoot_adj_iff.mp e).1,hn⟩
      exact h f he
  · rintro (hm | ⟨v,e,he,hc⟩) w f hcol
    · exact hm (patch_boundary_le_root D hroot f) hcol
    · have hvw : v ≠ w := by
        intro hh
        subst w
        exact (SimpleGraph.deleteEdges_adj.mp f).2 he
      exact φ.proper e (patch_boundary_le_root D hroot f) hvw (hc.trans hcol.symm)

/-- A finite recolouring of the actual patch, compatible with the exact
boundary slots, restores the whole original graph. No Kempe assumption. -/
theorem patch_recolour (D : Set (Sym2 V)) (hroot : s(x,y) ∈ D)
    (φ : ProperEdgeColouring (FanRoot G x y) k)
    (χ : ProperEdgeColouring (G.deleteEdges Dᶜ) k)
    (hcompat : ∀ {u v} (e : (G.deleteEdges Dᶜ).Adj u v),
      φ.Missing u (χ.colour e) ∨
        ∃ w, ∃ f : (FanRoot G x y).Adj u w, s(u,w) ∈ D ∧ φ.colour f = χ.colour e) :
    HasKColouring G k := by
  let ψ := φ.restrict (patch_boundary_le_root D hroot)
  exact ⟨ψ.restoreEdges χ (fun e => (patch_available_iff D hroot φ _ _).2 (hcompat e))⟩

end Main7A2
#print axioms Main7A2.patch_available_iff
#print axioms Main7A2.patch_recolour
