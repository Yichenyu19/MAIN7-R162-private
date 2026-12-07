import Main7A2.R68CNearSevenCaseTwoPreparation
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.NearSeven
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : Root G x y)
include R

/-- Case 2.2: the second bad stem is common-coloured. The actual
pivot and the general retained-palette lemma eliminate the pair. -/
theorem noncommon_common_bad_impossible (hG : ¬ HasKColouring G 7) (T : Table G x y)
    {z0 z t0 t : V} (hz0x : z0 ≠ x) (hzx : z ≠ x)
    (ht0x : t0 ≠ x) (ht0y : t0 ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (hzz0 : z ≠ z0) (hz0 : G.degree z0 = 7) (hz : G.degree z = 7)
    (ht0 : G.degree t0 ≤ 5) (ht : G.degree t ≤ 5)
    (f0 : (FanRoot G x y).Adj y z0) (g0 : (FanRoot G x y).Adj z0 t0)
    (f : (FanRoot G x y).Adj y z) (g : (FanRoot G x y).Adj z t)
    (hf0 : T.col.colour f0 ≠ T.gamma) (hf : T.col.colour f = T.gamma) : False := by
  classical
  obtain ⟨U,m,hU,ha0,hby,hmt,hm⟩ :=
    prepare_common_bad R hG T hz0x ht0x ht0y htx hty ht0 ht f0 g0 f g hf0 hf
  let a := U.col.colour f0
  let δ := U.gamma
  have haf : a ≠ δ := by dsimp [a,δ]; rw [hU.2.2.2.1 f0,hU.1]; exact hf0
  have hfU : U.col.colour f = δ := by dsimp [δ]; rw [hU.2.2.2.1 f,hU.1]; exact hf
  have haX : U.col.Missing x a := (palette R hG U haf).resolve_right (fun h => h f0 rfl)
  have hg0U : U.col.colour g0 = δ := strong_arm R hG U hz0x ht0x ht0y ht0 f0 g0 haf
  have hma : m ≠ a := by
    rcases hm with hm | hm
    · exact fun h => haf (h.symm.trans hm)
    · exact fun h => hm f0 h.symm
  have htz0 : t ≠ z0 := fun h => by rw [h] at ht; omega
  have hzt0 : z ≠ t0 := fun h => by rw [h] at hz; omega
  let e' : G.Adj z0 y := (fanRoot_adj_iff.mp f0).1.symm
  let f' : (FanRoot G z0 y).Adj y z :=
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp f).1.symm hzz0 f.ne.symm).symm
  let g' : (FanRoot G z0 y).Adj z t :=
    fanRoot_adj_of_ne (fanRoot_adj_iff.mp g).1 hzz0 f.ne.symm
  obtain ⟨P,hkeep,hY,haway,hX,hfill,harm,hz0m,ht0m⟩ :=
    r46c_generic_arm_pivot U.col R.edge f0 g0 ht0x ht0y haX ha0
  have hPδ : P.Missing z0 δ := hg0U ▸ hz0m
  have hPt : P.Missing t m := haway hty htx hma hmt
  have hPf : P.colour f' = δ :=
    (hkeep f f' (quartic_pair_ne f0.ne ht0y.symm)).trans hfU
  have hPg : P.colour g' = U.col.colour g :=
    hkeep g g' (quartic_pair_ne hzz0 hzt0)
  have hfK : P.colour f' ∉ AuditGeneralPalette.commonPresent P := by
    intro hh
    exact (mem_filter.mp hh).2.1 (hPf.symm ▸ hPδ)
  have hgK : P.colour g' ∉ AuditGeneralPalette.commonPresent P := by
    intro hh
    exact (mem_filter.mp hh).2.2 (hPg.symm ▸ hY _ hby)
  have hmK : m ∉ AuditGeneralPalette.commonPresent P := by
    intro hh
    rcases hm with he | he
    · exact (mem_filter.mp hh).2.1 (he.symm ▸ hPδ)
    · exact (mem_filter.mp hh).2.2 (hY _ he)
  exact Main7A2.AuditSpecial.NearSix.retained_arm_no_covered_vacancy hG e' (by omega) (by rw [R.dy]; decide)
    hzz0 htz0 hty P f' g' hfK hgK hmK hPt

end Main7A2.AuditSpecial.NearSeven
#print axioms Main7A2.AuditSpecial.NearSeven.noncommon_common_bad_impossible
