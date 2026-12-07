import Main7A2.R27CBetaKiteCutEither
import Main7A2.AuditFanMigration

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
variable {x y c : V} {β : Fin k}

/-- The other full neighbour of a beta-root can become the new root,
without changing any retained physical edge or the beta label. -/
theorem beta_switch_root (T : AuditBetaPath.BetaTable G x y β)
    (hxy : G.Adj x y) (hxc : (FanRoot G x y).Adj x c)
    (hfull : ∀ q, ¬ T.col.Missing c q) :
    ∃ U : AuditBetaPath.BetaTable G x c β, T.col.FanMove U.col ∧
      ∀ e : (FanRoot G x c).Adj x y, U.col.colour e = β := by
  classical
  have hcβ : T.col.colour hxc = β := by
    by_contra h
    exact ((T.missX _).2 h) hxc rfl
  have hm : T.col.Missing y (T.col.colour hxc) := by
    rw [hcβ]
    exact (T.missY β).2 rfl
  obtain ⟨ψ,hmv,hfill⟩ := T.col.exists_fanMove hxy hxc hm
  have hc : ψ.Missing c β := by
    rw [← hcβ]
    exact AuditMigration.new_leaf_missing hmv hxc
  have hmiss (q : Fin k) : ψ.Missing c q ↔ q = β := by
    refine ⟨?_,fun h => h.symm ▸ hc⟩
    intro hq
    by_contra hn
    obtain ⟨w,e,he⟩ := T.col.exists_colour_of_not_missing (hfull q)
    have hwx : w ≠ x := by
      intro h
      subst w
      exact hn (he.symm.trans ((T.col.symmetric hxc).symm.trans hcβ))
    have e' : (FanRoot G x c).Adj c w :=
      (fanRoot_adj_of_ne (fanRoot_adj_iff.mp e).1.symm hwx e.ne.symm).symm
    exact hq e' ((hmv.colour_kept e e').trans he)
  exact ⟨⟨ψ,fun q => (hmv.missing_centre q).trans (T.missX q),hmiss⟩,hmv,
    fun e => (hfill e).trans hcβ⟩

variable {P Q : SimpleGraph V}

/-- A reachability path can be transferred when every actual edge in
its starting component has a corresponding edge of the target graph. -/
theorem reachable_transfer_component {u v : V}
    (h : ∀ {a b}, P.Reachable u a → P.Adj a b → Q.Adj a b)
    (hr : P.Reachable u v) : Q.Reachable u v := by
  have hw := (P.reachable_iff_reflTransGen u v).1 hr
  clear hr
  induction hw with
  | refl => exact SimpleGraph.Reachable.rfl
  | tail p e ih =>
    exact ih.trans (h ((P.reachable_iff_reflTransGen _ _).2 p) e).reachable

end Main7A2
#print axioms Main7A2.beta_switch_root
#print axioms Main7A2.reachable_transfer_component
