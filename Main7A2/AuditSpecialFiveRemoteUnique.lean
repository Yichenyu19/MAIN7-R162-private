import Main7A2.AuditSpecialFiveActivePair

open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditReceiver
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y s : V}

private theorem endpointL {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    {v : V} {a b : Fin 7} (ha : φ.Missing v a) (hb : ¬ φ.Missing v b) :
    ∃! w, (φ.twoColour a b).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hb
  refine ⟨w,⟨e,.inr he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · exact (ha f hf).elim
  · by_contra hne
    exact φ.proper f e hne (hf.trans he.symm)

private theorem endpointR {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    {v : V} {a b : Fin 7} (ha : ¬ φ.Missing v a) (hb : φ.Missing v b) :
    ∃! w, (φ.twoColour a b).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing ha
  refine ⟨w,⟨e,.inl he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · by_contra hne
    exact φ.proper f e hne (hf.trans he.symm)
  · exact (hb f hf).elim



private theorem colour_fixed {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    {a b : Fin 7} {u w : V} (v : V) (f : P.Adj u w)
    (ha : φ.colour f ≠ a) (hb : φ.colour f ≠ b) :
    (φ.kempeSwap a b v).colour f = φ.colour f := by
  by_cases h : (φ.twoColour a b).Reachable v u
  · rw [φ.kempeSwap_colour_of_reachable a b f h,Equiv.swap_apply_of_ne_of_ne ha hb]
  · exact φ.kempeSwap_colour_of_not_reachable a b f h


namespace C5Table
variable {γ β a : Fin 7}

theorem spare_of_not_active (T : C5Table G x y s γ β a) (hc : SevenCritical G)
    (R : C5Root G x y s) (P : C5Arm G x y s) (hn : ¬ T.Active P) :
    T.col.colour P.leg = a ∧ T.col.Missing P.z β ∧ T.col.Missing P.z γ := by
  rcases T.signature hc R P with h | h | h
  · exact (hn (.inl h.1)).elim
  · exact (hn (.inr h.1)).elim
  · exact h

/-- A spare-coloured remote arm can be converted to either
distinguished colour without changing the normalized root or
any edge coloured outside the exchanged pair. -/
theorem move_spare (T : C5Table G x y s γ β a) (hc : SevenCritical G)
    (R : C5Root G x y s) (P : C5Arm G x y s) (hp : ¬ T.Active P)
    {c : Fin 7} (hc' : c = β ∨ c = γ) :
    ∃ U : C5Table G x y s γ β a, U.col.colour P.leg = c ∧
      (∀ u v (f : (FanRoot G x y).Adj u v), T.col.colour f ≠ a →
        T.col.colour f ≠ c → U.col.colour f = T.col.colour f) := by
  classical
  obtain ⟨hl,hzβ,hzγ⟩ := T.spare_of_not_active hc R P hp
  have hβγ : β ≠ γ := fun h => T.py (h ▸ T.my)
  have hycard := T.col.degree_add_fanMissing R.edge y
  simp only [R.dy,or_true,ite_true] at hycard
  have hyone : (T.col.retainedMissing univ y).card ≤ 1 := by omega
  have hya : ¬ T.col.Missing y a := by
    intro h
    exact T.ab (Finset.card_le_one.mp hyone a (by simp [retainedMissing,h])
      β (by simp [retainedMissing,T.my]))
  have hxa := (root_coverage hc R.edge R.dx R.dy T.col γ T.px T.py a T.ag).resolve_right hya
  have hxβ : ¬ T.col.Missing x β := fun h => hc.no_seven_colour ⟨T.col.restoreEdge β h T.my⟩
  have hza : ¬ T.col.Missing P.z a := fun h => h P.leg hl
  have he := second_low_stem_gamma hc R.edge R.dx R.dy (by rw [R.ds]) R.sx
    T.col γ T.px T.py R.second
  have hsg : ¬ T.col.Missing s γ := fun h => h R.second.symm ((T.col.symmetric R.second).symm.trans he)
  have sep : ¬ (T.col.twoColour a c).Reachable P.z x ∧
      ¬ (T.col.twoColour a c).Reachable P.z y ∧
      ¬ (T.col.twoColour a c).Reachable P.z s := by
    rcases hc' with hc' | hc'
    · subst c
      have hlink : (T.col.twoColour a β).Reachable x y := by
        by_contra hn
        let ρ := T.col.kempeSwap a β y
        have hx' : ρ.Missing x a :=
          (T.col.missing_kempeSwap_of_not_reachable a β a y x (fun h => hn h.symm)).2 hxa
        have hy' : ρ.Missing y a :=
          (T.col.missing_kempeSwap a β a y y SimpleGraph.Reachable.rfl).2 (by
            rw [Equiv.swap_apply_left]; exact T.my)
        exact hc.no_seven_colour ⟨ρ.restoreEdge a hx' hy'⟩
      have hsep := T.col.three_kempe_ends_separate R.edge.ne P.xz P.yz
        (endpointL T.col hxa hxβ) (endpointR T.col hya T.my)
        (endpointR T.col hza hzβ) hlink
      have hnx : ¬ (T.col.twoColour a β).Reachable P.z x := fun h => hsep h.symm
      have hny : ¬ (T.col.twoColour a β).Reachable P.z y := fun h => hnx (h.trans hlink.symm)
      let H := T.col.twoColour a β
      have closed {v : V} (h : Relation.ReflTransGen H.Adj s v) : v = s := by
        induction h with
        | refl => rfl
        | tail _ ed ih =>
          subst_vars
          rcases ed with ⟨f,hf | hf⟩
          · exact (T.ma f hf).elim
          · exact (T.ms f hf).elim
      have hns : ¬ H.Reachable P.z s := fun h => P.sz (closed
        ((H.reachable_iff_reflTransGen s P.z).1 h.symm)).symm
      exact ⟨hnx,hny,hns⟩
    · subst c
      have hlink := second_low_stem_link hc R.edge R.dx R.dy (by rw [R.ds])
        R.sx T.col γ a T.px T.py R.second T.ma (.inl rfl) hxa
      have hsep := T.col.three_kempe_ends_separate R.sx.symm P.xz P.sz
        (endpointL T.col hxa T.px) (endpointL T.col T.ma hsg)
        (endpointR T.col hza hzγ) hlink.symm
      have hnx : ¬ (T.col.twoColour a γ).Reachable P.z x := fun h => hsep h.symm
      have hns : ¬ (T.col.twoColour a γ).Reachable P.z s := fun h => hnx (h.trans hlink)
      have hys : (T.col.twoColour a γ).Reachable y s :=
        (show (T.col.twoColour a γ).Adj y s from ⟨R.second,.inr he⟩).reachable
      exact ⟨hnx,fun h => hns (h.trans hys),hns⟩
  obtain ⟨hnx,hny,hns⟩ := sep
  let ψ := T.col.kempeSwap a c P.z
  let U : C5Table G x y s γ β a :=
    ⟨ψ,fun h => T.px ((T.col.missing_kempeSwap_of_not_reachable a c γ P.z x hnx).1 h),
      fun h => T.py ((T.col.missing_kempeSwap_of_not_reachable a c γ P.z y hny).1 h),
      (T.col.missing_kempeSwap_of_not_reachable a c β P.z y hny).2 T.my,
      (T.col.missing_kempeSwap_of_not_reachable a c β P.z s hns).2 T.ms,
      (T.col.missing_kempeSwap_of_not_reachable a c a P.z s hns).2 T.ma,T.ab,T.ag⟩
  refine ⟨U,?_,?_⟩
  · change ψ.colour P.leg = c
    rw [T.col.kempeSwap_colour_of_reachable a c P.leg SimpleGraph.Reachable.rfl,hl,
      Equiv.swap_apply_left]
  · exact fun u v f ha hc' => colour_fixed T.col P.z f ha hc'

theorem active_spare_impossible (T : C5Table G x y s γ β a) (hc : SevenCritical G)
    (R : C5Root G x y s) (P Q : C5Arm G x y s)
    (hne : P.z ≠ Q.z) (hp : T.Active P) (hq : ¬ T.Active Q) : False := by
  have hβγ : β ≠ γ := fun h => T.py (h ▸ T.my)
  rcases hp with h | h
  · obtain ⟨U,hQ,hfix⟩ := T.move_spare hc R Q hq (.inl rfl : β = β ∨ β = γ)
    have hP := hfix P.z P.w P.leg (fun hn => T.ag (hn.symm.trans h))
      (fun hn => hβγ (hn.symm.trans h))
    exact U.active_pair_impossible hc R P Q hne (.inl (hP.trans h)) (.inr hQ)
  · obtain ⟨U,hQ,hfix⟩ := T.move_spare hc R Q hq (.inr rfl : γ = β ∨ γ = γ)
    have hP := hfix P.z P.w P.leg (fun hn => T.ab (hn.symm.trans h))
      (fun hn => hβγ (h.symm.trans hn))
    exact U.active_pair_impossible hc R P Q hne (.inr (hP.trans h)) (.inl hQ)

/-- There cannot be two distinct physical remote five endpoints,
regardless of their initial signatures. -/
theorem remote_endpoint_unique (T : C5Table G x y s γ β a) (hc : SevenCritical G)
    (R : C5Root G x y s) (P Q : C5Arm G x y s) : P.z = Q.z := by
  classical
  by_contra hne
  by_cases hp : T.Active P
  · by_cases hq : T.Active Q
    · exact T.active_pair_impossible hc R P Q hne hp hq
    · exact T.active_spare_impossible hc R P Q hne hp hq
  · by_cases hq : T.Active Q
    · exact T.active_spare_impossible hc R Q P (fun h => hne h.symm) hq hp
    · obtain ⟨U,hP,_⟩ := T.move_spare hc R P hp (.inl rfl : β = β ∨ β = γ)
      by_cases hq' : U.Active Q
      · exact U.active_pair_impossible hc R P Q hne (.inr hP) hq'
      · exact U.active_spare_impossible hc R P Q hne (.inr hP) hq'

end C5Table
end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.C5Table.spare_of_not_active
#print axioms Main7A2.AuditSpecial.C5Table.move_spare
#print axioms Main7A2.AuditSpecial.C5Table.active_spare_impossible
#print axioms Main7A2.AuditSpecial.C5Table.remote_endpoint_unique
