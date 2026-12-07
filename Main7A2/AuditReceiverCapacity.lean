import Main7A2.AuditReceiverSwap

open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Main7A2.AuditReceiver

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}

/-- Three distinct physical remote cubic supports cannot occur on
non-gamma stems: each uses at least three disjoint colours out of six. -/
theorem no_three_non_gamma (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (a b d : Arm G x y) (hab : a.w ≠ b.w) (had : a.w ≠ d.w) (hbd : b.w ≠ d.w)
    (ha : φ.colour a.stem ≠ γ) (hb : φ.colour b.stem ≠ γ)
    (hd : φ.colour d.stem ≠ γ) : False := by
  classical
  let A := a.slots φ
  let B := b.slots φ
  let D := d.slots φ
  let U := (univ : Finset (Fin 7)).erase γ
  have hU : U.card = 6 := by simp [U]
  have hA : A ⊆ U := a.slots_subset φ γ (a.colour_leg hc hxy hx hy φ γ hpx hpy ha)
  have hB : B ⊆ U := b.slots_subset φ γ (b.colour_leg hc hxy hx hy φ γ hpx hpy hb)
  have hD : D ⊆ U := d.slots_subset φ γ (d.colour_leg hc hxy hx hy φ γ hpx hpy hd)
  have hAB : Disjoint A B := arm_slots_disjoint hc hxy hx hy φ γ hpx hpy a b hab ha hb
  have hAD : Disjoint A D := arm_slots_disjoint hc hxy hx hy φ γ hpx hpy a d had ha hd
  have hBD : Disjoint B D := arm_slots_disjoint hc hxy hx hy φ γ hpx hpy b d hbd hb hd
  have hUD : Disjoint (A ∪ B) D := by
    apply Finset.disjoint_left.mpr
    intro m hm hn
    rcases mem_union.mp hm with h | h
    · exact Finset.disjoint_left.mp hAD h hn
    · exact Finset.disjoint_left.mp hBD h hn
  have hc' := card_le_card (Finset.union_subset (Finset.union_subset hA hB) hD)
  rw [card_union_of_disjoint hUD,card_union_of_disjoint hAB,hU] at hc'
  have ha' : 3 ≤ A.card := a.slot_card φ hxy
  have hb' : 3 ≤ B.card := b.slot_card φ hxy
  have hd' : 3 ≤ D.card := d.slot_card φ hxy
  omega

/-- At most two actual remote cubic supports, in any root table. -/
theorem no_three_remote_arms (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (a b d : Arm G x y) (hab : a.w ≠ b.w) (had : a.w ≠ d.w)
    (hbd : b.w ≠ d.w) : False := by
  classical
  by_cases ha : φ.colour a.stem = γ
  · have hb : φ.colour b.stem ≠ γ := fun h => φ.proper a.stem b.stem hab (ha.trans h.symm)
    have hd : φ.colour d.stem ≠ γ := fun h => φ.proper a.stem d.stem had (ha.trans h.symm)
    exact no_gamma_third_arm hc hxy hx hy φ γ hpx hpy b d a hbd hb hd ha
  · by_cases hb : φ.colour b.stem = γ
    · have hd : φ.colour d.stem ≠ γ := fun h => φ.proper b.stem d.stem hbd (hb.trans h.symm)
      exact no_gamma_third_arm hc hxy hx hy φ γ hpx hpy a d b had ha hd hb
    · by_cases hd : φ.colour d.stem = γ
      · exact no_gamma_third_arm hc hxy hx hy φ γ hpx hpy a b d hab ha hb hd
      · exact no_three_non_gamma hc hxy hx hy φ γ hpx hpy a b d hab had hbd ha hb hd

/-- Two distinct remote cubic supports exclude any six-neighbour. -/
theorem no_two_remote_with_six (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (a b : Arm G x y) (hab : a.w ≠ b.w)
    {s : V} (hs : G.degree s = 6) (e : (FanRoot G x y).Adj y s)
    (has : a.w ≠ s) (hbs : b.w ≠ s) : False := by
  classical
  by_cases ha : φ.colour a.stem = γ
  · have hb : φ.colour b.stem ≠ γ := fun h => φ.proper a.stem b.stem hab (ha.trans h.symm)
    have he : φ.colour e ≠ γ := fun h => φ.proper a.stem e has (ha.trans h.symm)
    exact six_stem_excludes_arm hc hxy hx hy φ γ hpx hpy b hb hs e he
  · by_cases hb : φ.colour b.stem = γ
    · have he : φ.colour e ≠ γ := fun h => φ.proper b.stem e hbs (hb.trans h.symm)
      exact six_stem_excludes_arm hc hxy hx hy φ γ hpx hpy a ha hs e he
    · exact two_arms_no_six hc hxy hx hy φ γ hpx hpy a b hab ha hb hs e

/-- The shared present colour exists for every real cubic-full
root-deletion table, without a new hypothesis. -/
theorem exists_shared_colour (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    ∃ γ : Fin 7, ¬ φ.Missing x γ ∧ ¬ φ.Missing y γ := by
  classical
  let A := φ.retainedMissing univ x
  let B := φ.retainedMissing univ y
  have ha := φ.degree_add_fanMissing hxy x
  have hb := φ.degree_add_fanMissing hxy y
  simp only [hx,true_or,ite_true] at ha
  simp only [hy,or_true,ite_true] at hb
  change 3 + A.card = 8 at ha
  change 7 + B.card = 8 at hb
  have hcap := Finset.card_union_le A B
  have hlt : (A ∪ B).card < (univ : Finset (Fin 7)).card := by
    simp only [card_univ,Fintype.card_fin]
    omega
  obtain ⟨γ,_,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hnA : γ ∉ A := fun h => hn (mem_union_left B h)
  have hnB : γ ∉ B := fun h => hn (mem_union_right A h)
  exact ⟨γ,by simpa [A,retainedMissing] using hnA,by simpa [B,retainedMissing] using hnB⟩

end Main7A2.AuditReceiver

#print axioms Main7A2.AuditReceiver.no_three_non_gamma
#print axioms Main7A2.AuditReceiver.no_three_remote_arms
#print axioms Main7A2.AuditReceiver.no_two_remote_with_six
#print axioms Main7A2.AuditReceiver.exists_shared_colour
