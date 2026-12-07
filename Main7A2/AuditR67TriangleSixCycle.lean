import Main7A2.AuditR67TriangleSixGeometry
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

theorem other_leg_eq_six (hc : SevenCritical G) (hz2 : (ActualClean G).card = 2)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hf : φ.colour T.stem ∉ commonPresent φ)
    (hl : φ.colour T.sixStem ∈ commonPresent φ)
    {q : Fin 7} (hq : φ.Missing s q) (hU : φ.colour T.legU = q)
    (hb : φ.colour T.leg ≠ φ.colour T.sixStem) :
    φ.colour T.legV = φ.colour T.sixStem := by
  classical
  have hleg := T.leg_common hc φ hf
  have hcard := commonPresent_card hc T.edge φ
  rw [T.dx,T.dy] at hcard
  have hpal : commonPresent φ = {φ.colour T.leg,φ.colour T.sixStem} := by
    symm
    apply eq_of_subset_of_card_le
    · intro c h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl <;> assumption
    · rw [card_pair hb]; omega
  have hwu := T.sideU.ne
  have hwv := T.sideV.ne
  have hVq : φ.colour T.legV ≠ q := by
    intro h
    exact φ.proper T.legV.symm T.legU.symm T.uv.symm
      ((φ.symmetric T.legV.symm).trans (h.trans (hU.symm.trans (φ.symmetric T.legU.symm).symm)))
  have hVb : φ.colour T.legV ≠ φ.colour T.leg := by
    intro h
    exact φ.proper T.legV.symm T.leg.symm hwv.symm
      ((φ.symmetric T.legV.symm).trans (h.trans (φ.symmetric T.leg.symm).symm))
  have hVR : φ.colour T.legV ∈ commonPresent φ := by
    by_contra hn
    exact ((T.unique_outside hc hz2 φ hf hl hq).2.2 _ hn hVq)
      T.legV.symm (φ.symmetric T.legV.symm)
  rw [hpal] at hVR
  simp only [mem_insert,mem_singleton] at hVR
  exact hVR.resolve_left hVb

/-- The alternating four-cycle is forced when the six vacancy is
in the five-root missing palette. -/
theorem sideV_eq_vacancy_y (hc : SevenCritical G) (hz2 : (ActualClean G).card = 2)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hf : φ.colour T.stem ∉ commonPresent φ)
    (hl : φ.colour T.sixStem ∈ commonPresent φ)
    {q : Fin 7} (hq : φ.Missing s q) (hyq : φ.Missing y q)
    (hU : φ.colour T.legU = q) :
    φ.colour T.sideV = q := by
  classical
  let a := φ.colour T.sixStem
  have hqa : q ≠ a := fun h => hyq T.sixStem h.symm
  have hqout := (T.unique_outside hc hz2 φ hf hl hq).1
  have hb := T.leg_ne_six_of_missing_y hc φ hf hq hyq
  have hV := T.other_leg_eq_six hc hz2 φ hf hl hq hU hb
  have hside := T.sideU_eq_six hc φ hf hl hb (hU.symm ▸ hqout)
  have hsep := single_edge_component_separate φ T.sixStem hyq hq T.zy T.zs
  have hzv : (φ.twoColour q a).Reachable z v :=
    (show (φ.twoColour q a).Adj z v from ⟨T.legV.symm,.inr ((φ.symmetric T.legV.symm).trans hV)⟩).reachable
  have hzu : (φ.twoColour q a).Reachable z u :=
    (show (φ.twoColour q a).Adj z u from ⟨T.legU.symm,.inl ((φ.symmetric T.legU.symm).trans hU)⟩).reachable
  have hzw : (φ.twoColour q a).Reachable z w := hzu.trans
    (show (φ.twoColour q a).Adj u w from ⟨T.sideU.symm,.inr ((φ.symmetric T.sideU.symm).trans hside)⟩).reachable
  let ψ := φ.kempeSwap q a z
  have hR := common_outside_swap_preserve hc T.edge φ hl (.inr rfl) hyq hsep
  have hf' : ψ.colour T.stem ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable q a T.stem hsep]
    exact hf
  have hlcol : ψ.colour T.sixStem = a := φ.kempeSwap_colour_of_not_reachable q a T.sixStem hsep
  have hl' : ψ.colour T.sixStem ∈ commonPresent ψ := by rw [hR,hlcol]; exact hl
  have hlegq : φ.colour T.leg ≠ q := fun h => hqout (h ▸ T.leg_common hc φ hf)
  have hlegcol : ψ.colour T.leg = φ.colour T.leg := by
    rw [φ.kempeSwap_colour_of_reachable q a T.leg hzw,
      Equiv.swap_apply_of_ne_of_ne hlegq hb]
  have hb' : ψ.colour T.leg ≠ ψ.colour T.sixStem := by rw [hlegcol,hlcol]; exact hb
  have hV' : ψ.colour T.legV = q := by
    rw [φ.kempeSwap_colour_of_reachable q a T.legV hzv,hV,Equiv.swap_apply_right]
  have hVout : ψ.colour T.legV ∉ commonPresent ψ := by rw [hR,hV']; exact hqout
  have hside' := T.flip.sideU_eq_six hc ψ hf' hl' hb' hVout
  change ψ.colour T.sideV = ψ.colour T.sixStem at hside'
  rw [hlcol,φ.kempeSwap_colour_of_reachable q a T.sideV hzw] at hside'
  have hh := congrArg (Equiv.swap q a) hside'
  simpa only [Equiv.swap_apply_self,Equiv.swap_apply_right] using hh

/-- The same four-cycle is forced for a vacancy in either
root palette. A root swap with a colour avoiding the side
under consideration reduces the other case to the five palette. -/
theorem sideV_eq_vacancy (hc : SevenCritical G) (hz2 : (ActualClean G).card = 2)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hf : φ.colour T.stem ∉ commonPresent φ)
    (hl : φ.colour T.sixStem ∈ commonPresent φ)
    {q : Fin 7} (hq : φ.Missing s q)
    (hU : φ.colour T.legU = q) :
    φ.colour T.sideV = q := by
  classical
  by_cases hyq : φ.Missing y q
  · exact T.sideV_eq_vacancy_y hc hz2 φ hf hl hq hyq hU
  have huniq := T.unique_outside hc hz2 φ hf hl hq
  have hxq : φ.Missing x q := by
    by_contra hn
    exact huniq.1 (mem_filter.mpr ⟨mem_univ _,hn,hyq⟩)
  have hcount := φ.degree_add_fanMissing T.edge y
  simp only [T.dy,or_true,ite_true] at hcount
  obtain ⟨p,hp,hpn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({φ.colour T.sideV} : Finset (Fin 7)).card < (φ.retainedMissing univ y).card by simp; omega)
  have hyp := (mem_filter.mp hp).2
  have hpne : p ≠ φ.colour T.sideV := by simpa using hpn
  have hpq : p ≠ q := fun h => hyq (h ▸ hyp)
  have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hyp
  have hzp := huniq.2.2 p hpout hpq
  obtain ⟨hzsep,_⟩ := five_six_exterior_outside_swap hc T.edge φ T.zx T.zy hxq hyp (.inr hzp)
  obtain ⟨hssep,_⟩ := five_six_exterior_outside_swap hc T.edge φ T.sx T.sixStem.ne.symm hxq hyp (.inl hq)
  let ψ := φ.kempeSwap q p x
  have hR := common_palette_swap_outside hc T.edge φ x huniq.1 hpout
  have hf' := outside_swap_keeps_outside hc T.edge φ x huniq.1 hpout T.stem hf
  have hl' : ψ.colour T.sixStem ∈ commonPresent ψ := by
    rw [hR,outside_swap_common_edge_fixed hc T.edge φ hxq hyp x T.sixStem hl]
    exact hl
  have hsq' := (φ.missing_kempeSwap_of_not_reachable q p q x s (fun h => hssep h.symm)).2 hq
  have hyq' : ψ.Missing y q :=
    (φ.missing_kempeSwap q p q x y (φ.reachable_missing_of_uncolourable hc.no_seven_colour q p hxq hyp)).2
      (by rw [Equiv.swap_apply_left]; exact hyp)
  have hU' : ψ.colour T.legU = q := by
    rw [ψ.symmetric T.legU,φ.kempeSwap_colour_of_not_reachable q p T.legU.symm (fun h => hzsep h.symm),
      ← φ.symmetric T.legU,hU]
  have hv := T.sideV_eq_vacancy_y hc hz2 ψ hf' hl' hsq' hyq' hU'
  by_contra hn
  by_cases hreach : (φ.twoColour q p).Reachable x w
  · rw [φ.kempeSwap_colour_of_reachable q p T.sideV hreach,
      Equiv.swap_apply_of_ne_of_ne hn hpne.symm] at hv
    exact hn hv
  · exact hn ((φ.kempeSwap_colour_of_not_reachable q p T.sideV hreach).symm.trans hv)

end CTriangleSix
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.CTriangleSix.other_leg_eq_six
#print axioms Main7A2.AuditSpecial.CTriangleSix.sideV_eq_vacancy_y
#print axioms Main7A2.AuditSpecial.CTriangleSix.sideV_eq_vacancy
