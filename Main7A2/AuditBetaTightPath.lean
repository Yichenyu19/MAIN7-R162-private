import Main7A2.AuditBetaRoot
open Main7 Main7.ProperEdgeColouring
noncomputable section
namespace Main7A2.AuditBetaPath
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
variable {x y : V} {β : Fin k}

/-- Specialized tight-path bound. Actual full Kempe components only.
Each new table preserves both root palettes and the stem colour. -/
theorem tight_path_no_two_missing (T : BetaTable G x y β) (hG : ¬ HasKColouring G k)
    {w z : V} (hxy : x ≠ y) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (e : (FanRoot G x y).Adj y w) (f : (FanRoot G x y).Adj z w)
    {p q : Fin k} (hpq : p ≠ q) (hp : T.col.Missing z p) (hq : T.col.Missing z q) :
    False := by
  classical
  let c := T.col.colour e
  have hcβ : c ≠ β := (T.missY β).2 rfl e
  have norm : ∃ U : BetaTable G x y β, U.col.colour e = c ∧
      U.col.Missing z β ∧ ∃ b : Fin k, b ≠ β ∧ U.col.Missing z b := by
    by_cases hβ : T.col.Missing z β
    · by_cases h : p = β
      · exact ⟨T,rfl,hβ,q,fun hqβ => hpq (h.trans hqβ.symm),hq⟩
      · exact ⟨T,rfl,hβ,p,h,hp⟩
    · have hpβ : p ≠ β := fun h => hβ (h ▸ hp)
      have hqβ : q ≠ β := fun h => hβ (h ▸ hq)
      obtain ⟨U,hy,hm,_⟩ := swap_away T hG hxy hxz.symm hyz.symm hpβ (.inl ⟨hp,hβ⟩)
      refine ⟨U,hy w e,?_,q,hqβ,?_⟩
      · exact (hm β).2 (by rw [Equiv.swap_apply_right]; exact hp)
      · exact (hm q).2 (by rw [Equiv.swap_apply_of_ne_of_ne hpq.symm hqβ]; exact hq)
  obtain ⟨T0,hc0,hβ0,b,hbβ,hb0⟩ := norm
  let g := T0.col.colour f
  have hgβ : g ≠ β := hβ0 f
  have hgb : g ≠ b := hb0 f
  have hg0 : ¬ T0.col.Missing z g := fun h => h f rfl
  obtain ⟨T1,hy1,hm1,hz1⟩ :=
    swap_away T0 hG hxy hxz.symm hyz.symm hgβ (.inr ⟨hg0,hβ0⟩)
  have hc1 : T1.col.colour e = c := (hy1 w e).trans hc0
  have hf1 : T1.col.colour f = β := by rw [hz1 w f]; exact Equiv.swap_apply_left g β
  have hg1 : T1.col.Missing z g := (hm1 g).2 (by rw [Equiv.swap_apply_left]; exact hβ0)
  have hb1 : T1.col.Missing z b := (hm1 b).2
    (by rw [Equiv.swap_apply_of_ne_of_ne hgb.symm hbβ]; exact hb0)
  have hc1p : ¬ T1.col.Missing z c := by
    intro h
    apply two_edge_obstruction T1 hG hxy hxw hxz e f hf1
    rw [hc1]
    exact h
  have hcg : c ≠ g := fun h => hc1p (h.symm ▸ hg1)
  have hcb : c ≠ b := fun h => hc1p (h.symm ▸ hb1)
  have hc0p : ¬ T0.col.Missing z c := by
    intro h
    apply hc1p
    exact (hm1 c).2 (by rw [Equiv.swap_apply_of_ne_of_ne hcg hcβ]; exact h)
  -- Resume from T0, not from a hybrid of T0 and T1.
  obtain ⟨T3,hy3,hm3,hz3⟩ :=
    swap_away T0 hG hxy hxz.symm hyz.symm hcβ (.inr ⟨hc0p,hβ0⟩)
  have hf3 : T3.col.colour f = g := by rw [hz3 w f]; exact Equiv.swap_apply_of_ne_of_ne hcg.symm hgβ
  have hc3 : T3.col.Missing z c := (hm3 c).2 (by rw [Equiv.swap_apply_left]; exact hβ0)
  have hb3 : T3.col.Missing z b := (hm3 b).2
    (by rw [Equiv.swap_apply_of_ne_of_ne hcb.symm hbβ]; exact hb0)
  have hβ3p : ¬ T3.col.Missing z β := by
    intro h
    apply hc0p
    have hh := (hm3 β).1 h
    rwa [Equiv.swap_apply_right] at hh
  obtain ⟨T4,hy4,hm4,hz4⟩ :=
    swap_away T3 hG hxy hxz.symm hyz.symm hbβ (.inl ⟨hb3,hβ3p⟩)
  have hf4 : T4.col.colour f = g := by rw [hz4 w f,hf3,Equiv.swap_apply_of_ne_of_ne hgb hgβ]
  have hc4 : T4.col.Missing z c := (hm4 c).2
    (by rw [Equiv.swap_apply_of_ne_of_ne hcb hcβ]; exact hc3)
  have hβ4 : T4.col.Missing z β := (hm4 β).2 (by rw [Equiv.swap_apply_right]; exact hb3)
  obtain ⟨T5,hy5,hm5,hz5⟩ :=
    swap_away T4 hG hxy hxz.symm hyz.symm hgβ (.inr ⟨fun h => h f hf4,hβ4⟩)
  have hf5 : T5.col.colour f = β := by rw [hz5 w f,hf4,Equiv.swap_apply_left]
  have hc5 : T5.col.Missing z c := (hm5 c).2
    (by rw [Equiv.swap_apply_of_ne_of_ne hcg hcβ]; exact hc4)
  have he5 : T5.col.colour e = c :=
    (hy5 w e).trans ((hy4 w e).trans ((hy3 w e).trans hc0))
  apply two_edge_obstruction T5 hG hxy hxw hxz e f hf5
  rwa [he5]

end Main7A2.AuditBetaPath
#print axioms Main7A2.AuditBetaPath.tight_path_no_two_missing
