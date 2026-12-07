import Main7A2.R27CBetaKiteRefill

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} {P Q : SimpleGraph V} {k : ℕ}

/-- If only one physical edge of a colour graph is removed, an original
reachable vertex lies in one of the two endpoint components. -/
theorem one_cut_reach_union (h : Q ≤ P) {a b v : V}
    (hcut : ∀ {w z}, P.Adj w z → ¬ Q.Adj w z →
      (w = a ∧ z = b) ∨ (w = b ∧ z = a))
    (hr : P.Reachable a v) : Q.Reachable a v ∨ Q.Reachable b v := by
  have hw := (P.reachable_iff_reflTransGen a v).1 hr
  clear hr
  induction hw with
  | refl => exact Or.inl SimpleGraph.Reachable.rfl
  | @tail w z hw e ih =>
    by_cases hq : Q.Adj w z
    · exact ih.imp (fun hu => hu.trans hq.reachable)
        (fun hu => hu.trans hq.reachable)
    · rcases hcut e hq with h1 | h2
      · exact Or.inr (h1.2.symm ▸ SimpleGraph.Reachable.rfl)
      · exact Or.inl (h2.2.symm ▸ SimpleGraph.Reachable.rfl)

variable [Fintype V] {G : SimpleGraph V} {x y u r z : V} {β δ : Fin k}

/-- In the cut needed by the final refill, the donor must be linked
to one of the two real root endpoints. No path-order oracle is used. -/
theorem beta_kite_cut_either (T : AuditBetaPath.BetaTable G x y β)
    (hG : ¬ HasKColouring G k)
    (hxr : x ≠ r) (hyr : y ≠ r) (hxy : x ≠ y)
    (e : (FanRoot G x y).Adj y u)
    (j : (FanRoot G x y).Adj u r) (l : (FanRoot G x y).Adj r z)
    (hj : T.col.colour j = δ)
    (hαδ : T.col.colour e ≠ δ)
    (hγδ : T.col.colour l ≠ δ) (hγβ : T.col.colour l ≠ β)
    (hδβ : δ ≠ β)
    (huy : (T.col.twoColour β δ).Reachable u y) :
    let ρ := T.col.restrict (armCut_le (G:=G) (x:=x) (y:=y) (u:=u) (s:=r) (t:=z))
    (ρ.twoColour δ β).Reachable u x ∨ (ρ.twoColour δ β).Reachable u y := by
  classical
  let H := armCut G x y u r z
  let hHP : H ≤ FanRoot G x y := armCut_le
  let ρ := T.col.restrict hHP
  let K := ρ.twoColour δ β
  let L := T.col.twoColour δ β
  have hαβ : T.col.colour e ≠ β := (T.missY β).2 rfl e
  have hEq : T.col.twoColour β δ = L := by
    ext v w
    exact exists_congr (fun _ => or_comm)
  have hy : L.Reachable u y := hEq ▸ huy
  have hx := hy.trans (T.col.reachable_missing_of_uncolourable hG δ β
    ((T.missX δ).2 hδβ) ((T.missY β).2 rfl)).symm
  have hsub : K ≤ L := twoColour_restrict_le T.col hHP δ β
  have hcut {v w : V} (h : L.Adj v w) (hn : ¬ K.Adj v w) :
      (v = u ∧ w = r) ∨ (v = r ∧ w = u) := by
    obtain ⟨f,hf⟩ := h
    by_cases heq : s(v,w) = s(y,u)
    · have hc : T.col.colour f = T.col.colour e := by
        rcases (Sym2.mk_eq_mk_iff (p:=(v,w)) (q:=(y,u))).mp heq with hh | hh
        · have hv : v = y := congrArg Prod.fst hh
          have hw : w = u := congrArg Prod.snd hh
          subst v; subst w
          rfl
        · have hv : v = u := congrArg Prod.fst hh
          have hw : w = y := congrArg Prod.snd hh
          subst v; subst w
          exact (T.col.symmetric e).symm
      exact False.elim (hf.elim (fun h => hαδ (hc.symm.trans h))
        (fun h => hαβ (hc.symm.trans h)))
    by_cases hlq : s(v,w) = s(r,z)
    · have hc : T.col.colour f = T.col.colour l := by
        rcases (Sym2.mk_eq_mk_iff (p:=(v,w)) (q:=(r,z))).mp hlq with hh | hh
        · have hv : v = r := congrArg Prod.fst hh
          have hw : w = z := congrArg Prod.snd hh
          subst v; subst w
          rfl
        · have hv : v = z := congrArg Prod.fst hh
          have hw : w = r := congrArg Prod.snd hh
          subst v; subst w
          exact (T.col.symmetric l).symm
      exact False.elim (hf.elim (fun h => hγδ (hc.symm.trans h))
        (fun h => hγβ (hc.symm.trans h)))
    by_cases hjq : s(v,w) = s(u,r)
    · rcases (Sym2.mk_eq_mk_iff (p:=(v,w)) (q:=(u,r))).mp hjq with hh | hh
      · exact Or.inl ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
      · exact Or.inr ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
    have f' : H.Adj v w := fanRoot_adj_iff.mpr
      ⟨fanRoot_adj_iff.mpr ⟨fanRoot_adj_iff.mpr ⟨f,heq⟩,hlq⟩,hjq⟩
    exact False.elim (hn ⟨f',hf⟩)
  change K.Reachable u x ∨ K.Reachable u y
  by_contra hn
  push Not at hn
  have hrx := (one_cut_reach_union hsub (fun h h' => hcut h h') hx).resolve_left hn.1
  have hry := (one_cut_reach_union hsub (fun h h' => hcut h h') hy).resolve_left hn.2
  have hrδ : ρ.Missing r δ := by
    rw [← hj,T.col.symmetric j]
    exact missing_of_restrict_cut T.col hHP j.symm (fun h => armCut_no_us h.symm)
  have hxδ : ρ.Missing x δ := fun _ h => (T.missX δ).2 hδβ (hHP h)
  have hyβ : ρ.Missing y β := fun _ h => (T.missY β).2 rfl (hHP h)
  exact linked_missing_excludes_opposite ρ hxr.symm hyr.symm hxy hrδ hxδ hyβ hrx hry

end Main7A2
#print axioms Main7A2.one_cut_reach_union
#print axioms Main7A2.beta_kite_cut_either
