import Main7A2.AuditFiveSixCommonArmNormalize
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y s t : V} {R : TwoSixRoot G x y s t} {a : Fin 7}

namespace CommonArmTable

/-- A remote low arm on the other common stem can only use the
common six stem's colour. The outside-leg case is excluded by
actual protected normalization and three-endpoint separation. -/
theorem common_stem_leg (T : CommonArmTable R a) (hc : SevenCritical G)
    {w z : V} (hzx : z ≠ x) (hzy : z ≠ y) (hzs : z ≠ s)
    (hz : G.degree z ≤ 5)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj z w)
    (hf : T.col.colour f = a) :
    T.col.colour g = T.col.colour R.stemT := by
  classical
  by_contra hgb
  have hga : T.col.colour g ≠ a := by
    intro h
    exact T.col.proper g.symm f.symm hzy
      (by rw [T.col.symmetric g.symm,T.col.symmetric f.symm,h,hf])
  have hgo : T.col.colour g ∉ commonPresent T.col := by
    rw [T.palette hc]
    simp [hga,hgb]
  obtain ⟨U,hgy,hstar⟩ := T.normalize_outside_leg hc hzx hzy hzs hz g hgo
  obtain ⟨W,hza,hgy',hstar'⟩ := U.prepare_common_vacancy hc hzx hzy hzs hz g hgy
  have hf' : W.col.colour f = a := ((hstar' w f).trans (hstar w f)).trans hf
  let d := W.col.colour g
  have hdout : d ∉ commonPresent W.col := fun h => (mem_filter.mp h).2.2 hgy'
  have hsd : ¬ W.col.Missing s d := fun h => hdout
    (five_six_retained_six_missing hc R.edge R.dx R.dy R.ds R.sx W.col R.stemS W.keepS h)
  have hzd : ¬ W.col.Missing z d := fun h => h g rfl
  have hsy := five_six_retained_six_link hc R.edge R.dx R.dy R.ds R.sx
    W.col R.stemS W.keepS a d W.missingS hdout (hgy' R.stemS) (.inr rfl) hgy'
  have hyw : (W.col.twoColour d a).Reachable y w :=
    (show (W.col.twoColour d a).Adj y w from ⟨f,.inr hf'⟩).reachable
  have hzw : (W.col.twoColour d a).Reachable z w :=
    (show (W.col.twoColour d a).Adj z w from ⟨g,.inl rfl⟩).reachable
  exact W.col.three_kempe_ends_separate R.stemS.ne hzy.symm hzs.symm
    (NearOrbit.endpoint_of_missing_present W.col hgy' (mem_filter.mp W.commonA).2.2)
    (NearOrbit.endpoint_of_present_missing W.col hsd W.missingS)
    (NearOrbit.endpoint_of_present_missing W.col hzd hza) hsy.symm
    (hyw.trans hzw.symm)

end CommonArmTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.CommonArmTable.common_stem_leg
