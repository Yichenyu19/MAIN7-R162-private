import Main7A2.R68CNearSevenCaseOne
import Main7A2.AuditR86NearSixPivotProjection
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.NearSeven
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : Root G x y)
include R

/-- At a low endpoint presenting the common colour, reserve one
centre vacancy and a prescribed leaf vacancy simultaneously. -/
theorem prepare_pivot (hG : ¬ HasKColouring G 7) (T : Table G x y)
    {t : V} (htx : t ≠ x) (hty : t ≠ y) (ht : G.degree t ≤ 5)
    {a : Fin 7} (ha : T.col.Missing x a)
    (hg : ¬ T.col.Missing t T.gamma) :
    ∃ (U : Table G x y) (m : Fin 7), Protected T U ∧
      U.col.Missing t a ∧ U.col.Missing y m ∧ U.col.Missing t m := by
  classical
  obtain ⟨S,m,hS,hmy,hmt⟩ := centre_vacancy_low R hG T htx hty ht
  have haS := (hS.2.1 a).2 ha
  have hgS : ¬ S.col.Missing t S.gamma := by
    intro hm
    obtain ⟨v,e,he⟩ := T.col.exists_colour_of_not_missing hg
    exact hm e ((hS.2.2.2.2.1 e he).trans hS.1.symm)
  have ham : a ≠ m := fun h => hG ⟨S.col.restoreEdge a haS (h.symm ▸ hmy)⟩
  by_cases hat : S.col.Missing t a
  · exact ⟨S,m,hS,hat,hmy,hmt⟩
  have hcnt := S.col.degree_add_fanMissing R.edge t
  simp only [htx,hty,or_self,ite_false,Nat.add_zero] at hcnt
  obtain ⟨d,hd,hdn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({m}:Finset (Fin 7)).card < (S.col.retainedMissing univ t).card by simp; omega)
  have hdt := (mem_filter.mp hd).2
  have hdm : d ≠ m := fun h => hdn (by simp [h])
  have hdg : d ≠ S.gamma := fun h => hgS (h ▸ hdt)
  have hda : d ≠ a := fun h => hat (h ▸ hdt)
  have finish (W : Table G x y) (hW : Protected S W)
      {b : Fin 7} (hby : W.col.Missing y b) (hbt : W.col.Missing t b)
      (hbm : b ≠ m) (hmW : W.col.Missing t m) :
      ∃ (U : Table G x y) (m' : Fin 7), Protected T U ∧
        U.col.Missing t a ∧ U.col.Missing y m' ∧ U.col.Missing t m' := by
    obtain ⟨U,hU,hmiss,_,_⟩ :=
      cross_swap R hG W htx hty ((hW.2.1 a).2 haS) hby (.inr hbt)
    refine ⟨U,m,protected_trans hS (protected_trans hW hU),
      (hmiss a).2 (by rw [Equiv.swap_apply_left]; exact hbt),
      (hU.2.2.1 m).2 ((hW.2.2.1 m).2 hmy),?_⟩
    exact (hmiss m).2 (by rw [Equiv.swap_apply_of_ne_of_ne ham.symm hbm.symm]; exact hmW)
  rcases palette R hG S hdg with hdx | hdy
  · have hcy := S.col.degree_add_fanMissing R.edge y
    simp [R.dy] at hcy
    obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({m}:Finset (Fin 7)).card < (S.col.retainedMissing univ y).card by simp; omega)
    have hby := (mem_filter.mp hb).2
    have hbm : b ≠ m := fun h => hbn (by simp [h])
    obtain ⟨W,hW,hmiss,_,_⟩ := cross_swap R hG S htx hty hdx hby (.inl hdt)
    exact finish W hW ((hW.2.2.1 b).2 hby)
      ((hmiss b).2 (by rw [Equiv.swap_apply_right]; exact hdt)) hbm
      ((hmiss m).2 (by rw [Equiv.swap_apply_of_ne_of_ne hdm.symm hbm.symm]; exact hmt))
  · exact finish S (protected_refl S) hdy hdt hdm hmt

/-- Every centre-missing colour at a strong-arm endpoint on
a noncommon stem is linked to the centre by the common colour. -/
theorem strong_arm_centre_link (hG : ¬ HasKColouring G 7) (T : Table G x y)
    {z t : V} (hzx : z ≠ x) (htx : t ≠ x) (hty : t ≠ y)
    (ht : G.degree t ≤ 5)
    (f : (FanRoot G x y).Adj y z) (g : (FanRoot G x y).Adj z t)
    (hf : T.col.colour f ≠ T.gamma) {m : Fin 7}
    (hmy : T.col.Missing y m) (hmt : T.col.Missing t m) :
    (T.col.twoColour T.gamma m).Reachable t y := by
  classical
  by_contra hn
  have hg := strong_arm R hG T hzx htx hty ht f g hf
  have hmx : ¬ T.col.Missing x m := fun h => hG ⟨T.col.restoreEdge m h hmy⟩
  let ψ := T.col.kempeSwap T.gamma m t
  have hpx : ¬ ψ.Missing x T.gamma := by
    by_cases h : (T.col.twoColour T.gamma m).Reachable t x
    · intro hm
      have hh := (T.col.missing_kempeSwap T.gamma m T.gamma t x h).1 hm
      rw [Equiv.swap_apply_left] at hh
      exact hmx hh
    · exact fun hm => T.px ((T.col.missing_kempeSwap_of_not_reachable _ _ _ _ _ h).1 hm)
  let U : Table G x y := ⟨ψ,T.gamma,hpx,
    fun h => T.py ((T.col.missing_kempeSwap_of_not_reachable _ _ _ _ _ hn).1 h)⟩
  have hfU : U.col.colour f ≠ U.gamma := by
    change ψ.colour f ≠ T.gamma
    rw [T.col.kempeSwap_colour_of_not_reachable _ _ f hn]
    exact hf
  have hgU := strong_arm R hG U hzx htx hty ht f g hfU
  have he : ψ.colour g = m := by
    rw [ψ.symmetric g,T.col.kempeSwap_colour_of_reachable _ _ g.symm SimpleGraph.Reachable.rfl,
      T.col.symmetric g.symm,hg,Equiv.swap_apply_left]
  exact T.py (he.symm.trans hgU ▸ hmy)

end Main7A2.AuditSpecial.NearSeven
#print axioms Main7A2.AuditSpecial.NearSeven.prepare_pivot
#print axioms Main7A2.AuditSpecial.NearSeven.strong_arm_centre_link
