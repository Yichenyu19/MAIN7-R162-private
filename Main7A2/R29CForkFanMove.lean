import Main7A2.R29CForkMigrated

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
variable {x y z : V}

theorem fanRoot_flip_le : FanRoot G y x ≤ FanRoot G x y := by
  intro v w e
  obtain ⟨h,hn⟩ := fanRoot_adj_iff.mp e
  exact fanRoot_adj_iff.mpr ⟨h,fun he => hn (he.trans Sym2.eq_swap)⟩

def flipRoot (φ : ProperEdgeColouring (FanRoot G x y) k) :
    ProperEdgeColouring (FanRoot G y x) k := φ.restrict fanRoot_flip_le

theorem flipRoot_missing (φ : ProperEdgeColouring (FanRoot G x y) k)
    (v : V) (q : Fin k) : (flipRoot φ).Missing v q ↔ φ.Missing v q := by
  constructor
  · intro h w e
    exact h (fanRoot_flip_le e)
  · intro h w e
    exact h (fanRoot_flip_le e)

/-- An old leaf gains just the colour of the moved spoke; all its
other vacancies persist. -/
theorem fanMove_old_leaf_missing_other
    {φ : ProperEdgeColouring (FanRoot G x y) k}
    {ψ : ProperEdgeColouring (FanRoot G x z) k}
    (hmv : φ.FanMove ψ)
    (e : (FanRoot G x y).Adj x z)
    (hfill : ∀ h : (FanRoot G x z).Adj x y, ψ.colour h = φ.colour e)
    {q : Fin k} (hq : q ≠ φ.colour e) (hy : φ.Missing y q) :
    ψ.Missing y q := by
  intro v f he
  by_cases hv : v = x
  · subst v
    exact hq (he.symm.trans ((ψ.symmetric f).trans (hfill f.symm)))
  · have f' : (FanRoot G x y).Adj y v :=
      (fanRoot_adj_of_ne (fanRoot_adj_iff.mp f).1.symm hv f.ne.symm).symm
    exact hy f' ((hmv.colour_kept f' f).symm.trans he)

end Main7A2
#print axioms Main7A2.flipRoot_missing
#print axioms Main7A2.fanMove_old_leaf_missing_other
