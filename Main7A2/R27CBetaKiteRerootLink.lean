import Main7A2.R27CBetaSwitchRoot

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
variable {x y c u r z : V} {β δ : Fin k}

/-- If the donor is on the old y-side of the beta/delta cut, switching
the physical root to the other parent makes that side reach x. -/
theorem beta_kite_reroot_cut_link
    (T : AuditBetaPath.BetaTable G x y β)
    (U : AuditBetaPath.BetaTable G x c β)
    (hmv : T.col.FanMove U.col)
    (hfill : ∀ e : (FanRoot G x c).Adj x y, U.col.colour e = β)
    (hxy : G.Adj x y) (hyc : y ≠ c)
    (hxc : x ≠ c) (hxu : x ≠ u) (hxr : x ≠ r) (hxz : x ≠ z)
    (e : (FanRoot G x y).Adj c u)
    (heδ : T.col.colour e ≠ δ) (heβ : T.col.colour e ≠ β)
    (hy : ((T.col.restrict (armCut_le (G:=G) (x:=x) (y:=y)
      (u:=u) (s:=r) (t:=z))).twoColour δ β).Reachable u y)
    (hnx : ¬ ((T.col.restrict (armCut_le (G:=G) (x:=x) (y:=y)
      (u:=u) (s:=r) (t:=z))).twoColour δ β).Reachable u x) :
    ((U.col.restrict (armCut_le (G:=G) (x:=x) (y:=c)
      (u:=u) (s:=r) (t:=z))).twoColour δ β).Reachable u x := by
  classical
  let H := armCut G x y u r z
  let J := armCut G x c u r z
  let hH : H ≤ FanRoot G x y := armCut_le
  let hJ : J ≤ FanRoot G x c := armCut_le
  let ρ := T.col.restrict hH
  let σ := U.col.restrict hJ
  let P := ρ.twoColour δ β
  let Q := σ.twoColour δ β
  change ¬ P.Reachable u x at hnx
  have transfer {v w : V} (hr : P.Reachable u v) (hd : P.Adj v w) : Q.Adj v w := by
    obtain ⟨f,hf⟩ := hd
    have hfw := hr.trans (show P.Adj v w from ⟨f,hf⟩).reachable
    have hvx : v ≠ x := fun h => hnx (h ▸ hr)
    have hwx : w ≠ x := fun h => hnx (h ▸ hfw)
    have ho : (FanRoot G x y).Adj v w := hH f
    have hn : s(v,w) ≠ s(x,c) := by
      intro h
      rcases (Sym2.mk_eq_mk_iff (p:=(v,w)) (q:=(x,c))).mp h with h' | h'
      · exact hvx (congrArg Prod.fst h')
      · exact hwx (congrArg Prod.snd h')
    have hcu : s(v,w) ≠ s(c,u) := by
      intro h
      have hc : T.col.colour ho = T.col.colour e := by
        rcases (Sym2.mk_eq_mk_iff (p:=(v,w)) (q:=(c,u))).mp h with h' | h'
        · have hv : v = c := congrArg Prod.fst h'
          have hw : w = u := congrArg Prod.snd h'
          subst v; subst w
          rfl
        · have hv : v = u := congrArg Prod.fst h'
          have hw : w = c := congrArg Prod.snd h'
          subst v; subst w
          exact (T.col.symmetric e).symm
      exact hf.elim (fun h => heδ (hc.symm.trans h)) (fun h => heβ (hc.symm.trans h))
    have hn' : (FanRoot G x c).Adj v w :=
      fanRoot_adj_iff.mpr ⟨(fanRoot_adj_iff.mp ho).1,hn⟩
    have fj : J.Adj v w := fanRoot_adj_iff.mpr
      ⟨fanRoot_adj_iff.mpr ⟨fanRoot_adj_iff.mpr ⟨hn',hcu⟩,
        (fanRoot_adj_iff.mp (fanRoot_adj_iff.mp f).1).2⟩,
        (fanRoot_adj_iff.mp f).2⟩
    refine ⟨fj,?_⟩
    change U.col.colour (hJ fj) = δ ∨ U.col.colour (hJ fj) = β
    rw [hmv.colour_kept ho (hJ fj)]
    exact hf
  have hy' : Q.Reachable u y := reachable_transfer_component transfer hy
  have hroot : (FanRoot G x c).Adj x y := fanRoot_spoke_iff.mpr ⟨hxy,hyc⟩
  have hroot' : J.Adj x y := fanRoot_adj_of_ne
    (fanRoot_adj_of_ne (fanRoot_adj_of_ne hroot hxc hxu) hxr hxz) hxu hxr
  have hcol : σ.colour hroot' = β := hfill (hJ hroot')
  exact hy'.trans (show Q.Adj y x from
    ⟨hroot'.symm,Or.inr ((σ.symmetric hroot').symm.trans hcol)⟩).reachable

end Main7A2
#print axioms Main7A2.beta_kite_reroot_cut_link
