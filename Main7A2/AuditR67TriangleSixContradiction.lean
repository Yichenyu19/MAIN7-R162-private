import Main7A2.AuditR67TriangleSixCycle
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace CTriangleSix
variable {x y w z s u v : V} (T : CTriangleSix G x y w z s u v)
include T

theorem outside_on_other_leg (hc : SevenCritical G) (hz2 : (ActualClean G).card = 2)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hf : φ.colour T.stem ∉ commonPresent φ)
    (hl : φ.colour T.sixStem ∈ commonPresent φ)
    {q : Fin 7} (hq : φ.Missing s q) :
    φ.colour T.legU = q ∨ φ.colour T.legV = q := by
  classical
  by_contra hn
  push Not at hn
  have huniq := T.unique_outside hc hz2 φ hf hl hq
  have hleg := T.leg_common hc φ hf
  have hUR : φ.colour T.legU ∈ commonPresent φ := by
    by_contra h
    exact (huniq.2.2 _ h hn.1) T.legU.symm (φ.symmetric T.legU.symm)
  have hVR : φ.colour T.legV ∈ commonPresent φ := by
    by_contra h
    exact (huniq.2.2 _ h hn.2) T.legV.symm (φ.symmetric T.legV.symm)
  have hsub : ({φ.colour T.leg,φ.colour T.legU,φ.colour T.legV} : Finset (Fin 7)) ⊆ commonPresent φ := by
    intro c h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> assumption
  have h1 : φ.colour T.leg ≠ φ.colour T.legU := by
    intro h
    exact φ.proper T.leg.symm T.legU.symm T.sideU.ne
      ((φ.symmetric T.leg.symm).trans (h.trans (φ.symmetric T.legU.symm).symm))
  have h2 : φ.colour T.leg ≠ φ.colour T.legV := by
    intro h
    exact φ.proper T.leg.symm T.legV.symm T.sideV.ne
      ((φ.symmetric T.leg.symm).trans (h.trans (φ.symmetric T.legV.symm).symm))
  have h3 : φ.colour T.legU ≠ φ.colour T.legV := by
    intro h
    exact φ.proper T.legU.symm T.legV.symm T.uv
      ((φ.symmetric T.legU.symm).trans (h.trans (φ.symmetric T.legV.symm).symm))
  have h := card_le_card hsub
  have hcR := commonPresent_card hc T.edge φ
  rw [T.dx,T.dy] at hcR
  have hc3 : ({φ.colour T.leg,φ.colour T.legU,φ.colour T.legV} : Finset (Fin 7)).card = 3 := by
    rw [card_insert_of_notMem (by simp [h1,h2]),card_pair h3]
  omega

/-- Swap the exterior component and compare the rigid four-cycle.
The retained root stem puts w on the disjoint root component. -/
theorem impossible_oriented_missing_y (hc : SevenCritical G) (hz2 : (ActualClean G).card = 2)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hf : φ.colour T.stem ∉ commonPresent φ)
    (hl : φ.colour T.sixStem ∈ commonPresent φ)
    {q : Fin 7} (hq : φ.Missing s q) (hyq : φ.Missing y q)
    (hU : φ.colour T.legU = q) : False := by
  classical
  let r := φ.colour T.stem
  have hrx : φ.Missing x r := by
    by_contra h
    exact hf (mem_filter.mpr ⟨mem_univ _,h,fun hm => hm T.stem rfl⟩)
  have hrq : r ≠ q := fun h => hyq T.stem h
  have huniq := T.unique_outside hc hz2 φ hf hl hq
  have hzr := huniq.2.2 r hf hrq
  have hv := T.sideV_eq_vacancy_y hc hz2 φ hf hl hq hyq hU
  obtain ⟨hxsep,hysep⟩ := five_six_exterior_outside_swap hc T.edge φ T.zx T.zy hrx hyq (.inl hzr)
  have hwsep : ¬ (φ.twoColour r q).Reachable z w := by
    intro h
    exact hysep (h.trans (show (φ.twoColour r q).Adj y w from ⟨T.stem,.inl rfl⟩).reachable.symm)
  let ψ := φ.kempeSwap r q z
  have hR := common_palette_swap_outside hc T.edge φ z hf huniq.1
  have hf' := outside_swap_keeps_outside hc T.edge φ z hf huniq.1 T.stem hf
  have hl' : ψ.colour T.sixStem ∈ commonPresent ψ := by
    rw [hR,outside_swap_common_edge_fixed hc T.edge φ hrx hyq z T.sixStem hl]
    exact hl
  have hzq' : ψ.Missing z q :=
    (φ.missing_kempeSwap r q q z z SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hzr)
  have hzs : (φ.twoColour r q).Reachable z s := by
    by_contra hn
    have hsq' := (φ.missing_kempeSwap_of_not_reachable r q q z s hn).2 hq
    exact r67_C_six_no_shared_outside hc hz2 T.edge T.dx T.dy T.dw T.dz T.ezw T.ds T.sx
      ψ T.stem T.sixStem hf' hl' (by rw [hR]; exact huniq.1) hzq' hsq'
  have hsr' : ψ.Missing s r :=
    (φ.missing_kempeSwap r q r z s hzs).2 (by rw [Equiv.swap_apply_left]; exact hq)
  have hzu : (φ.twoColour r q).Reachable z u :=
    (show (φ.twoColour r q).Adj z u from ⟨T.legU.symm,.inr ((φ.symmetric T.legU.symm).trans hU)⟩).reachable
  have hU' : ψ.colour T.legU = r := by
    rw [φ.kempeSwap_colour_of_reachable r q T.legU hzu,hU,Equiv.swap_apply_right]
  have hv' := T.sideV_eq_vacancy hc hz2 ψ hf' hl' hsr' hU'
  have hkeep := φ.kempeSwap_colour_of_not_reachable r q T.sideV hwsep
  exact hrq (hv'.symm.trans (hkeep.trans hv))

theorem impossible_missing_y (hc : SevenCritical G) (hz2 : (ActualClean G).card = 2)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hf : φ.colour T.stem ∉ commonPresent φ)
    (hl : φ.colour T.sixStem ∈ commonPresent φ)
    {q : Fin 7} (hq : φ.Missing s q) (hyq : φ.Missing y q) : False := by
  rcases T.outside_on_other_leg hc hz2 φ hf hl hq with h | h
  · exact T.impossible_oriented_missing_y hc hz2 φ hf hl hq hyq h
  · exact T.flip.impossible_oriented_missing_y hc hz2 φ hf hl hq hyq h

/-- No actual root table can have both a retained C and a common
six stem in the two-clean case. The proof uses both real triangles. -/
theorem impossible (hc : SevenCritical G) (hz2 : (ActualClean G).card = 2)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hf : φ.colour T.stem ∉ commonPresent φ)
    (hl : φ.colour T.sixStem ∈ commonPresent φ) : False := by
  classical
  obtain ⟨q,hq'⟩ := six_missing_singleton T.edge T.ds T.sx T.sixStem.ne.symm φ
  have hq : φ.Missing s q := (mem_filter.mp (show q ∈ φ.retainedMissing univ s by rw [hq']; simp)).2
  by_cases hyq : φ.Missing y q
  · exact T.impossible_missing_y hc hz2 φ hf hl hq hyq
  have hqout := (T.unique_outside hc hz2 φ hf hl hq).1
  have hxq : φ.Missing x q := by
    by_contra hn
    exact hqout (mem_filter.mpr ⟨mem_univ _,hn,hyq⟩)
  have hcount := φ.degree_add_fanMissing T.edge y
  simp only [T.dy,or_true,ite_true] at hcount
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  have hyp := (mem_filter.mp hp).2
  have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hyp
  obtain ⟨hssep,_⟩ := five_six_exterior_outside_swap hc T.edge φ T.sx T.sixStem.ne.symm hxq hyp (.inl hq)
  let ψ := φ.kempeSwap q p x
  have hR := common_palette_swap_outside hc T.edge φ x hqout hpout
  have hf' := outside_swap_keeps_outside hc T.edge φ x hqout hpout T.stem hf
  have hl' : ψ.colour T.sixStem ∈ commonPresent ψ := by
    rw [hR,outside_swap_common_edge_fixed hc T.edge φ hxq hyp x T.sixStem hl]
    exact hl
  have hsq' := (φ.missing_kempeSwap_of_not_reachable q p q x s (fun h => hssep h.symm)).2 hq
  have hyq' : ψ.Missing y q :=
    (φ.missing_kempeSwap q p q x y (φ.reachable_missing_of_uncolourable hc.no_seven_colour q p hxq hyp)).2
      (by rw [Equiv.swap_apply_left]; exact hyp)
  exact T.impossible_missing_y hc hz2 ψ hf' hl' hsq' hyq'

end CTriangleSix
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.CTriangleSix.outside_on_other_leg
#print axioms Main7A2.AuditSpecial.CTriangleSix.impossible_oriented_missing_y
#print axioms Main7A2.AuditSpecial.CTriangleSix.impossible_missing_y
#print axioms Main7A2.AuditSpecial.CTriangleSix.impossible
