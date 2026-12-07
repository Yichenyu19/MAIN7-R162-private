import Main7A2.AuditFiveSixStrongPair
open Main7 Main7.ProperEdgeColouring
namespace Main7A2.AuditSpecial
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- Changing the actual deleted edge by a fan move preserves
every complete two-colour graph not using the moved colour. -/
theorem fanMove_twoColour_eq {x y s : V}
    {φ : ProperEdgeColouring (FanRoot G y x) k}
    {ψ : ProperEdgeColouring (FanRoot G y s) k}
    (hm : φ.FanMove ψ) (l : (FanRoot G y x).Adj y s)
    (hfill : ∀ f : (FanRoot G y s).Adj y x, ψ.colour f = φ.colour l)
    {p q : Fin k} (hp : p ≠ φ.colour l) (hq : q ≠ φ.colour l) :
    φ.twoColour p q = ψ.twoColour p q := by
  classical
  ext u v
  constructor
  · rintro ⟨ed,hcol⟩
    have e' : (FanRoot G y s).Adj u v := by
      apply fanRoot_adj_iff.mpr
      refine ⟨(fanRoot_adj_iff.mp ed).1,?_⟩
      intro he
      rcases (Sym2.mk_eq_mk_iff (p := (u,v)) (q := (y,s))).mp he with h | h
      · have hu := congrArg Prod.fst h
        have hv := congrArg Prod.snd h
        dsimp at hu hv
        subst u
        subst v
        exact hcol.elim (fun h => hp h.symm) (fun h => hq h.symm)
      · have hu := congrArg Prod.fst h
        have hv := congrArg Prod.snd h
        dsimp at hu hv
        subst u
        subst v
        rw [φ.symmetric ed] at hcol
        exact hcol.elim (fun h => hp h.symm) (fun h => hq h.symm)
    exact ⟨e',by rw [hm.colour_kept ed e']; exact hcol⟩
  · rintro ⟨ed,hcol⟩
    have e' : (FanRoot G y x).Adj u v := by
      apply fanRoot_adj_iff.mpr
      refine ⟨(fanRoot_adj_iff.mp ed).1,?_⟩
      intro he
      rcases (Sym2.mk_eq_mk_iff (p := (u,v)) (q := (y,x))).mp he with h | h
      · have hu := congrArg Prod.fst h
        have hv := congrArg Prod.snd h
        dsimp at hu hv
        subst u
        subst v
        rw [hfill ed] at hcol
        exact hcol.elim (fun h => hp h.symm) (fun h => hq h.symm)
      · have hu := congrArg Prod.fst h
        have hv := congrArg Prod.snd h
        dsimp at hu hv
        subst u
        subst v
        rw [ψ.symmetric ed,hfill ed.symm] at hcol
        exact hcol.elim (fun h => hp h.symm) (fun h => hq h.symm)
    exact ⟨e',by rw [← hm.colour_kept e' ed]; exact hcol⟩

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.fanMove_twoColour_eq
