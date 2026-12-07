import Main7A2.AuditRemotePresentFive

open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditReceiver
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Reusable exact single-edge switch: all palettes and incident
edge colours outside the two physical endpoints are preserved. -/
theorem special_swap_common (hc : SevenCritical G) {x y s : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s ≤ 5) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ β : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (hβ : φ.Missing y β) (hsβ : φ.Missing s β)
    (e : (FanRoot G x y).Adj y s) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      ¬ ψ.Missing x β ∧ ¬ ψ.Missing y β ∧ ψ.Missing y γ ∧ ψ.Missing s γ ∧
      (∀ v, v ≠ y → v ≠ s → ∀ m, ψ.Missing v m ↔ φ.Missing v m) ∧
      (∀ v u, v ≠ y → v ≠ s → ∀ f : (FanRoot G x y).Adj v u, ψ.colour f = φ.colour f) ∧
      (∀ w, w ≠ s → ∀ f : (FanRoot G x y).Adj y w, ψ.colour f = φ.colour f) := by
  classical
  have he := second_low_stem_gamma hc hxy hx hy hs hsx φ γ hpx hpy e
  have hes : φ.colour e.symm = γ := (φ.symmetric e).symm.trans he
  have hxβ : ¬ φ.Missing x β := fun h => hc.no_seven_colour ⟨φ.restoreEdge β h hβ⟩
  let H := φ.twoColour β γ
  have closed {u v : V} (hu : u = y ∨ u = s) (hv : H.Adj u v) : v = y ∨ v = s := by
    rcases hu with rfl | rfl
    · rcases hv with ⟨a,ha | ha⟩
      · exact (hβ a ha).elim
      · right
        by_contra hn
        exact φ.proper a e hn (ha.trans he.symm)
    · rcases hv with ⟨a,ha | ha⟩
      · exact (hsβ a ha).elim
      · left
        by_contra hn
        exact φ.proper a e.symm hn (ha.trans hes.symm)
  have reach {v : V} (hv : Relation.ReflTransGen H.Adj y v) : v = y ∨ v = s := by
    induction hv with
    | refl => exact .inl rfl
    | tail _ h ih => exact closed ih h
  have outside (v : V) (hy : v ≠ y) (hs : v ≠ s) : ¬ H.Reachable y v := fun h =>
    (reach ((H.reachable_iff_reflTransGen y v).1 h)).elim hy hs
  have hsy : H.Reachable y s := (show H.Adj y s from ⟨e,.inr he⟩).reachable
  let ψ := φ.kempeSwap β γ y
  refine ⟨ψ,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun h => hxβ ((φ.missing_kempeSwap_of_not_reachable β γ β y x
      (outside x hxy.ne hsx.symm)).1 h)
  · intro h
    have hh := (φ.missing_kempeSwap β γ β y y SimpleGraph.Reachable.rfl).1 h
    rw [Equiv.swap_apply_left] at hh
    exact hpy hh
  · exact (φ.missing_kempeSwap β γ γ y y SimpleGraph.Reachable.rfl).2 (by
      rw [Equiv.swap_apply_right]; exact hβ)
  · exact (φ.missing_kempeSwap β γ γ y s hsy).2 (by rw [Equiv.swap_apply_right]; exact hsβ)
  · exact fun v hv hs m => φ.missing_kempeSwap_of_not_reachable β γ m y v (outside v hv hs)
  · exact fun v u hv hs f => φ.kempeSwap_colour_of_not_reachable β γ f (outside v hv hs)
  · intro w hw f
    rw [φ.kempeSwap_colour_of_reachable β γ f SimpleGraph.Reachable.rfl,
      Equiv.swap_apply_of_ne_of_ne (fun h => hβ f h)
        (fun h => φ.proper f e hw (h.trans he.symm))]

/-- In a normalized table, presentation of either of the two
distinguished colours at a remote degree-five endpoint forces the
actual leg to use that colour. -/
theorem special_beta_present_leg (hc : SevenCritical G) {x y s w z : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s ≤ 5) (hsx : s ≠ x)
    (hz : G.degree z ≤ 5) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hsz : s ≠ z) (hws : w ≠ s)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ β : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (hβ : φ.Missing y β) (hsβ : φ.Missing s β)
    (e : (FanRoot G x y).Adj y s)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj z w)
    (hp : ¬ φ.Missing z β) : φ.colour g = β := by
  obtain ⟨ψ,hx',hy',_,_,hM,hcol,hstem⟩ :=
    special_swap_common hc hxy hx hy hs hsx φ γ β hpx hpy hβ hsβ e
  have hf : ψ.colour f ≠ β := by rw [hstem w hws f]; exact hβ f
  have hpp : ¬ ψ.Missing z β := fun h => hp ((hM z hyz.symm hsz.symm β).1 h)
  have hg := AuditTight.remote_present_arm_colour_le_five hc hxy hx hy hz hxw hxz hyz
    ψ β hx' hy' f hf g hpp
  exact (hcol z w hyz.symm hsz.symm g).symm.trans hg

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.special_swap_common
#print axioms Main7A2.AuditSpecial.special_beta_present_leg
