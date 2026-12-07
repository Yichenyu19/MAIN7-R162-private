import Main7A2.AuditSpecialFiveSignature

open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditReceiver
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y s : V}

structure C5Root (G : SimpleGraph V) [DecidableRel G.Adj] (x y s : V) where
  edge : G.Adj x y
  dx : G.degree x = 3
  dy : G.degree y = 7
  ds : G.degree s = 5
  sx : s ≠ x
  second : (FanRoot G x y).Adj y s

structure C5Arm (G : SimpleGraph V) [DecidableRel G.Adj] (x y s : V) where
  w : V
  z : V
  dz : G.degree z = 5
  xw : x ≠ w
  xz : x ≠ z
  yz : y ≠ z
  sz : s ≠ z
  ws : w ≠ s
  stem : (FanRoot G x y).Adj y w
  leg : (FanRoot G x y).Adj z w

structure C5Table (G : SimpleGraph V) (x y s : V) (γ β a : Fin 7) where
  col : ProperEdgeColouring (FanRoot G x y) 7
  px : ¬ col.Missing x γ
  py : ¬ col.Missing y γ
  my : col.Missing y β
  ms : col.Missing s β
  ma : col.Missing s a
  ab : a ≠ β
  ag : a ≠ γ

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



private theorem missing_fixed {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    {a b m : Fin 7} (v u : V) (ha : m ≠ a) (hb : m ≠ b) :
    (φ.kempeSwap a b v).Missing u m ↔ φ.Missing u m := by
  by_cases h : (φ.twoColour a b).Reachable v u
  · rw [φ.missing_kempeSwap a b m v u h,Equiv.swap_apply_of_ne_of_ne ha hb]
  · exact φ.missing_kempeSwap_of_not_reachable a b m v u h

private theorem colour_fixed {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    {a b : Fin 7} {u w : V} (v : V) (f : P.Adj u w)
    (ha : φ.colour f ≠ a) (hb : φ.colour f ≠ b) :
    (φ.kempeSwap a b v).colour f = φ.colour f := by
  by_cases h : (φ.twoColour a b).Reachable v u
  · rw [φ.kempeSwap_colour_of_reachable a b f h,Equiv.swap_apply_of_ne_of_ne ha hb]
  · exact φ.kempeSwap_colour_of_not_reachable a b f h

private theorem degree_five_two_missing (R : C5Root G x y s)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {v : V} (hv : G.degree v = 5)
    (hvx : v ≠ x) (hvy : v ≠ y) {a b c : Fin 7}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : φ.Missing v a) (hb : φ.Missing v b) :
    ¬ φ.Missing v c := by
  classical
  intro hc
  let M := φ.retainedMissing univ v
  have hd := φ.degree_add_fanMissing R.edge v
  simp only [hv,hvx,hvy,or_self,ite_false,Nat.add_zero] at hd
  change 5 + M.card = 7 at hd
  have hsub : ({a,b,c} : Finset (Fin 7)) ⊆ M := by
    intro m hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with h | h | h
    · subst m; simp [M,retainedMissing,ha]
    · subst m; simp [M,retainedMissing,hb]
    · subst m; simp [M,retainedMissing,hc]
  have hcard := card_le_card hsub
  simp [hab,hac,hbc,hab.symm,hac.symm,hbc.symm] at hcard
  omega

namespace C5Table
variable {γ β a : Fin 7}

theorem signature (T : C5Table G x y s γ β a) (hc : SevenCritical G)
    (R : C5Root G x y s) (P : C5Arm G x y s) :
    (T.col.colour P.leg = γ ∧ T.col.Missing P.z β ∧ T.col.Missing P.z a) ∨
    (T.col.colour P.leg = β ∧ T.col.Missing P.z γ ∧ T.col.Missing P.z a) ∨
    (T.col.colour P.leg = a ∧ T.col.Missing P.z β ∧ T.col.Missing P.z γ) :=
  special_five_signature hc R.edge R.dx R.dy R.ds R.sx P.dz P.xw P.xz P.yz
    P.sz P.ws T.col γ β a T.px T.py T.my T.ms T.ma T.ab T.ag R.second P.stem P.leg

def Active (T : C5Table G x y s γ β a) (P : C5Arm G x y s) : Prop :=
  T.col.colour P.leg = γ ∨ T.col.colour P.leg = β

private theorem bg (T : C5Table G x y s γ β a) : β ≠ γ := fun h => T.py (h ▸ T.my)

theorem active_data (T : C5Table G x y s γ β a) (hc : SevenCritical G)
    (R : C5Root G x y s) (P : C5Arm G x y s) (hp : T.Active P)
    {b : Fin 7} (hb : b ≠ β) (hg : b ≠ γ) (ha : b ≠ a) :
    T.col.Missing P.z a ∧ ¬ T.col.Missing P.z b := by
  rcases T.signature hc R P with h | h | h
  · exact ⟨h.2.2,degree_five_two_missing R T.col P.dz P.xz.symm P.yz.symm
      T.ab.symm hb.symm ha.symm h.2.1 h.2.2⟩
  · exact ⟨h.2.2,degree_five_two_missing R T.col P.dz P.xz.symm P.yz.symm
      T.ag.symm hg.symm ha.symm h.2.1 h.2.2⟩
  · exact False.elim (hp.elim (fun q => T.ag (h.1.symm.trans q))
      (fun q => T.ab (h.1.symm.trans q)))

/-- An active arm must be the opposite endpoint of every spare
change from s to a colour outside the distinguished triple. -/
theorem active_spare_link (T : C5Table G x y s γ β a) (hc : SevenCritical G)
    (R : C5Root G x y s) (P : C5Arm G x y s) (hp : T.Active P)
    {b : Fin 7} (hb : b ≠ β) (hg : b ≠ γ) (ha : b ≠ a) :
    (T.col.twoColour a b).Reachable s P.z := by
  classical
  have hd := T.active_data hc R P hp hb hg ha
  let ψ := T.col.kempeSwap a b s
  let U : C5Table G x y s γ β b :=
    ⟨ψ,fun h => T.px ((missing_fixed T.col s x T.ag.symm hg.symm).1 h),
      fun h => T.py ((missing_fixed T.col s y T.ag.symm hg.symm).1 h),
      (missing_fixed T.col s y T.ab.symm hb.symm).2 T.my,
      (missing_fixed T.col s s T.ab.symm hb.symm).2 T.ms,
      (T.col.missing_kempeSwap a b b s s SimpleGraph.Reachable.rfl).2 (by
        rw [Equiv.swap_apply_right]; exact T.ma),hb,hg⟩
  have hcol : ψ.colour P.leg = T.col.colour P.leg := by
    rcases hp with h | h
    · exact colour_fixed T.col s P.leg (fun hn => T.ag (hn.symm.trans h)) (fun hn => hg (hn.symm.trans h))
    · exact colour_fixed T.col s P.leg (fun hn => T.ab (hn.symm.trans h)) (fun hn => hb (hn.symm.trans h))
  have hp' : U.Active P := by
    rcases hp with h | h
    · exact .inl (hcol.trans h)
    · exact .inr (hcol.trans h)
  have hzB : ψ.Missing P.z b := by
    rcases U.signature hc R P with h | h | h
    · exact h.2.2
    · exact h.2.2
    · exact False.elim (hp'.elim (fun q => hg (h.1.symm.trans q))
        (fun q => hb (h.1.symm.trans q)))
  by_contra hn
  exact hd.2 ((T.col.missing_kempeSwap_of_not_reachable a b b s P.z hn).1 hzB)

theorem active_pair_impossible (T : C5Table G x y s γ β a) (hc : SevenCritical G)
    (R : C5Root G x y s) (P Q : C5Arm G x y s)
    (hne : P.z ≠ Q.z) (hp : T.Active P) (hq : T.Active Q) : False := by
  classical
  obtain ⟨b,hbU,hbnot⟩ := exists_mem_notMem_of_card_lt_card
    (show ({β,γ,a} : Finset (Fin 7)).card < (univ : Finset (Fin 7)).card by
      simp [T.bg,T.ab.symm,T.ag.symm])
  have hb : b ≠ β := fun h => hbnot (by simp [h])
  have hg : b ≠ γ := fun h => hbnot (by simp [h])
  have ha : b ≠ a := fun h => hbnot (by simp [h])
  have hsb := degree_five_two_missing R T.col R.ds R.sx R.second.ne.symm
    T.ab.symm hb.symm ha.symm T.ms T.ma
  have hP := T.active_data hc R P hp hb hg ha
  have hQ := T.active_data hc R Q hq hb hg ha
  exact T.col.three_kempe_ends_separate P.sz Q.sz hne
    (endpointL T.col T.ma hsb) (endpointL T.col hP.1 hP.2)
    (endpointL T.col hQ.1 hQ.2) (T.active_spare_link hc R P hp hb hg ha)
    (T.active_spare_link hc R Q hq hb hg ha)

end C5Table
end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.C5Table.signature
#print axioms Main7A2.AuditSpecial.C5Table.active_data
#print axioms Main7A2.AuditSpecial.C5Table.active_spare_link
#print axioms Main7A2.AuditSpecial.C5Table.active_pair_impossible
