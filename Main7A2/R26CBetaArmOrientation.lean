import Main7A2.R26CBetaArmCutOrder

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
variable {x y u s t : V} {β : Fin k}

private theorem reachable_preserves_pred {P : SimpleGraph V} (B : V → Prop)
    (closed : ∀ {v w}, B v → P.Adj v w → B w)
    {v w : V} (hv : B v) (hr : P.Reachable v w) : B w := by
  have h := (P.reachable_iff_reflTransGen v w).1 hr
  clear hr
  induction h with
  | refl => exact hv
  | tail _ e ih => exact closed ih e

/-- A complete normalized arm is necessarily oriented toward the middle
vertex after cutting the first and last coloured edges. The third cut
has colour beta, not one of the two colours of the chain. -/
theorem beta_arm_cut_orientation (T : AuditBetaPath.BetaTable G x y β)
    (hG : ¬ HasKColouring G k)
    (hxy : x ≠ y) (hxu : x ≠ u) (hxs : x ≠ s) (hxt : x ≠ t)
    (hys : y ≠ s) (hyt : y ≠ t) (hut : u ≠ t)
    (e : (FanRoot G x y).Adj y u)
    (f : (FanRoot G x y).Adj u s)
    (g : (FanRoot G x y).Adj s t)
    (hf : T.col.colour f = β)
    (ha : T.col.Missing t (T.col.colour e))
    (hb : T.col.Missing t β)
    (hγβ : T.col.colour g ≠ β) :
    let ρ := T.col.restrict (armCut_le (G:=G) (x:=x) (y:=y) (u:=u) (s:=s) (t:=t))
    (ρ.twoColour (T.col.colour e) (T.col.colour g)).Reachable s u ∧
      ¬ (ρ.twoColour (T.col.colour e) (T.col.colour g)).Reachable s y := by
  classical
  let α := T.col.colour e
  let γ := T.col.colour g
  have hαβ : α ≠ β := (T.missY β).2 rfl e
  have hαγ : α ≠ γ := fun h => ha g.symm ((T.col.symmetric g).symm.trans h.symm)
  let H := armCut G x y u s t
  let ρ := T.col.restrict (armCut_le (G:=G) (x:=x) (y:=y) (u:=u) (s:=s) (t:=t))
  let K := ρ.twoColour α γ
  let L := T.col.twoColour α γ
  have ht := beta_arm_forced_link T hG hxy hxu hxs hxt e f g hf ha hb hγβ
  have hyα : ρ.Missing y α := missing_of_restrict_cut T.col armCut_le e armCut_no_yu
  have huα : ρ.Missing u α := by
    change ρ.Missing u (T.col.colour e)
    rw [T.col.symmetric e]
    exact missing_of_restrict_cut T.col armCut_le e.symm (fun h => armCut_no_yu h.symm)
  have hsγ : ρ.Missing s γ := missing_of_restrict_cut T.col armCut_le g armCut_no_st
  have disj : K.Reachable s u ∨ K.Reachable s y := by
    by_contra hn
    push_neg at hn
    have closed {v w : V} (hv : K.Reachable s v ∨ v = t) (ed : L.Adj v w) :
        K.Reachable s w ∨ w = t := by
      obtain ⟨d,hd⟩ := ed
      by_cases hvt : v = t
      · subst v
        have hcol : T.col.colour d = γ := hd.resolve_left (ha d)
        have hws : w = s := by
          by_contra h
          exact T.col.proper d g.symm h (hcol.trans (T.col.symmetric g))
        exact Or.inl (hws.symm ▸ SimpleGraph.Reachable.rfl)
      have hv' := hv.resolve_right hvt
      by_cases heq : s(v,w) = s(y,u)
      · rcases (Sym2.mk_eq_mk_iff (p := (v,w)) (q := (y,u))).mp heq with h | h
        · have he : v = y := congrArg Prod.fst h
          exact False.elim (hn.2 (he ▸ hv'))
        · have he : v = u := congrArg Prod.fst h
          exact False.elim (hn.1 (he ▸ hv'))
      by_cases hgq : s(v,w) = s(s,t)
      · rcases (Sym2.mk_eq_mk_iff (p := (v,w)) (q := (s,t))).mp hgq with h | h
        · exact Or.inr (congrArg Prod.snd h)
        · exact False.elim (hvt (congrArg Prod.fst h))
      by_cases hfq : s(v,w) = s(u,s)
      · have hcol : T.col.colour d = β := by
          rcases (Sym2.mk_eq_mk_iff (p := (v,w)) (q := (u,s))).mp hfq with h | h
          · have hvu : v = u := congrArg Prod.fst h
            have hws : w = s := congrArg Prod.snd h
            subst v; subst w
            exact hf
          · have hvs : v = s := congrArg Prod.fst h
            have hwu : w = u := congrArg Prod.snd h
            subst v; subst w
            exact (T.col.symmetric f).symm.trans hf
        exact False.elim (hd.elim (fun h => hαβ (h.symm.trans hcol))
          (fun h => hγβ (h.symm.trans hcol)))
      have d' : H.Adj v w := fanRoot_adj_iff.mpr
        ⟨fanRoot_adj_iff.mpr ⟨fanRoot_adj_iff.mpr ⟨d,heq⟩,hgq⟩,hfq⟩
      exact Or.inl (hv'.trans (show K.Adj v w from ⟨d',hd⟩).reachable)
    have hr : K.Reachable s y ∨ y = t :=
      reachable_preserves_pred (P:=L) (fun v => K.Reachable s v ∨ v = t)
        (fun h e => closed h e) (Or.inr rfl) ht
    exact hn.2 (hr.resolve_right hyt)
  have notboth (hy : K.Reachable s y) (hu : K.Reachable s u) : False := by
    have hsa : ¬ ρ.Missing s α := fun hm =>
      hys (NearOrbit.isolated_of_two_missing ρ hm hsγ hy)
    have hyg : ¬ ρ.Missing y γ := fun hm =>
      hys.symm (NearOrbit.isolated_of_two_missing ρ hyα hm hy.symm)
    have hug : ¬ ρ.Missing u γ := fun hm =>
      f.ne.symm (NearOrbit.isolated_of_two_missing ρ huα hm hu.symm)
    exact ρ.three_kempe_ends_separate hys.symm f.ne.symm e.ne
      (NearOrbit.endpoint_of_present_missing ρ hsa hsγ)
      (NearOrbit.endpoint_of_missing_present ρ hyα hyg)
      (NearOrbit.endpoint_of_missing_present ρ huα hug) hy hu
  have hny : ¬ K.Reachable s y := by
    intro hy
    have hnu : ¬ K.Reachable s u := notboth hy
    exact beta_arm_cut_order T hG hys hyt hut e f g hf ha hb hγβ hy hnu
  exact ⟨disj.resolve_right hny,hny⟩

end Main7A2
#print axioms Main7A2.beta_arm_cut_orientation
