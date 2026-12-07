import Main7.FanShift

open Main7
namespace Main7A2.AuditMigration
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
open Main7.ProperEdgeColouring

/-- A real root move along a spoke creates the old spoke colour
as a vacancy at the new leaf, preserving its previous vacancies. -/
theorem new_leaf_missing {x y z : V}
    {φ : ProperEdgeColouring (FanRoot G x y) k}
    {ψ : ProperEdgeColouring (FanRoot G x z) k}
    (hm : φ.FanMove ψ) (e : (FanRoot G x y).Adj x z) :
    ψ.Missing z (φ.colour e) := by
  intro v h hcol
  have hold : (FanRoot G x y).Adj z v :=
    fanRoot_adj_of_ne (fanRoot_adj_iff.mp h).1 e.ne.symm (fanRoot_spoke_iff.mp e).2
  have hvx : v ≠ x := by
    intro hv
    subst v
    exact (fanRoot_adj_iff.mp h).2 (Sym2.eq_swap (a := z) (b := x))
  exact φ.proper hold e.symm hvx
    ((hm.colour_kept hold h).symm.trans (hcol.trans (φ.symmetric e)))

/-- A two-step fan becomes a fan whose two spokes both have
their colours missing at the new root leaf. -/
theorem migrate_two_spokes {x y z t : V}
    (φ : ProperEdgeColouring (FanRoot G x y) k)
    (hxy : G.Adj x y)
    (e : (FanRoot G x y).Adj x z)
    (f : (FanRoot G x y).Adj x t)
    (htz : t ≠ z)
    (hy : φ.Missing y (φ.colour e))
    (hz : φ.Missing z (φ.colour f)) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x z) k,
      φ.FanMove ψ ∧
      (∀ g : (FanRoot G x z).Adj x y, ψ.Missing z (ψ.colour g)) ∧
      (∀ g : (FanRoot G x z).Adj x t, ψ.Missing z (ψ.colour g)) := by
  obtain ⟨ψ,hm,hfill⟩ := φ.exists_fanMove hxy e hy
  refine ⟨ψ,hm,?_,?_⟩
  · intro g
    rw [hfill g]
    exact new_leaf_missing hm e
  · intro g
    rw [hm.colour_kept f g]
    exact hm.missing_away e.ne.symm (fanRoot_spoke_iff.mp e).2 hz

end Main7A2.AuditMigration
#print axioms Main7A2.AuditMigration.new_leaf_missing
#print axioms Main7A2.AuditMigration.migrate_two_spokes
