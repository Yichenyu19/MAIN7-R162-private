import Main7A2.R25CPatchRecolour

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} {G : SimpleGraph V} {k : ℕ} {x y a b : V}

/-- If the new root lies in the patch, its boundary graph is unchanged. -/
theorem patch_boundary_new_root (D : Set (Sym2 V)) (hr : s(a,b) ∈ D) :
    (FanRoot G a b).deleteEdges D = G.deleteEdges D := by
  ext u v
  simp only [SimpleGraph.deleteEdges_adj,fanRoot_adj_iff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun e => h.2 (e.symm ▸ hr)⟩,h.2⟩⟩

/-- Arbitrary legal recolouring of a patch with any new missing root
edge in that patch. Its outside colour table is preserved exactly. -/
theorem patch_reroot (D : Set (Sym2 V))
    (hold : s(x,y) ∈ D) (hnew : s(a,b) ∈ D)
    (φ : ProperEdgeColouring (FanRoot G x y) k)
    (χ : ProperEdgeColouring ((FanRoot G a b).deleteEdges Dᶜ) k)
    (hcompat : ∀ {u v} (e : ((FanRoot G a b).deleteEdges Dᶜ).Adj u v),
      φ.Missing u (χ.colour e) ∨
        ∃ w, ∃ f : (FanRoot G x y).Adj u w,
          s(u,w) ∈ D ∧ φ.colour f = χ.colour e) :
    ∃ ψ : ProperEdgeColouring (FanRoot G a b) k,
      ∀ {u v} (e : (G.deleteEdges D).Adj u v),
        ψ.colour (patch_boundary_le_root D hnew e) =
          φ.colour (patch_boundary_le_root D hold e) := by
  classical
  let η : ProperEdgeColouring ((FanRoot G a b).deleteEdges D) k :=
    (φ.restrict (patch_boundary_le_root D hold)).restrict (by
      rw [patch_boundary_new_root D hnew])
  have hm : ∀ {u v} (e : ((FanRoot G a b).deleteEdges Dᶜ).Adj u v),
      η.Missing u (χ.colour e) := by
    intro u v e w f
    have hF : (G.deleteEdges D).Adj u w :=
      SimpleGraph.deleteEdges_adj.mpr
        ⟨(fanRoot_adj_iff.mp (SimpleGraph.deleteEdges_adj.mp f).1).1,
          (SimpleGraph.deleteEdges_adj.mp f).2⟩
    exact ((patch_available_iff D hold φ u (χ.colour e)).2 (hcompat e)) hF
  refine ⟨η.restoreEdges χ hm,?_⟩
  intro u v e
  have f : ((FanRoot G a b).deleteEdges D).Adj u v :=
    SimpleGraph.deleteEdges_adj.mpr
      ⟨patch_boundary_le_root D hnew e,(SimpleGraph.deleteEdges_adj.mp e).2⟩
  exact restoreEdges_colour_on_retained η χ hm f

end Main7A2
#print axioms Main7A2.patch_boundary_new_root
#print axioms Main7A2.patch_reroot
