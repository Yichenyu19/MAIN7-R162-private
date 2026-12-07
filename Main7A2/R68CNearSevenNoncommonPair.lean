import Main7A2.R68CNearSevenProtected
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.NearSeven
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : Root G x y)
include R

/-- CLMZ Case 1.1, first subcase, on actual seven-colour tables.
Both stems are noncommon, and the retained nonfull stem excludes
a strong arm on the other stem. -/
theorem noncommon_low_noncommon_impossible (hG : ¬ HasKColouring G 7)
    (T : Table G x y) {z0 z t : V}
    (hz0x : z0 ≠ x) (hz0y : z0 ≠ y)
    (hzx : z ≠ x) (htx : t ≠ x) (hty : t ≠ y)
    (h0 : G.degree z0 < 7) (ht : G.degree t ≤ 5)
    (f0 : (FanRoot G x y).Adj y z0) (f : (FanRoot G x y).Adj y z)
    (g : (FanRoot G x y).Adj z t)
    (hf0 : T.col.colour f0 ≠ T.gamma) (hf : T.col.colour f ≠ T.gamma) : False := by
  classical
  have hg := strong_arm R hG T hzx htx hty ht f g hf
  have hcnt := T.col.degree_add_fanMissing R.edge z0
  simp only [hz0x,hz0y,or_self,ite_false,Nat.add_zero] at hcnt
  obtain ⟨a,ha⟩ := card_pos.mp
    (show 0 < (T.col.retainedMissing univ z0).card by omega)
  have ham := (mem_filter.mp ha).2
  have he := stem_missing_only R hG T hz0x hz0y f0 hf0 ham
  have h0γ : T.col.Missing z0 T.gamma := he ▸ ham
  have htz : t ≠ z0 := by
    intro h
    subst t
    exact h0γ g.symm ((T.col.symmetric g.symm).trans hg)
  obtain ⟨U,m,hU,hmy,hmt⟩ := centre_vacancy_low R hG T htx hty ht
  have h0U : U.col.Missing z0 U.gamma := hU.1.symm ▸ hU.2.2.2.2.2 z0 h0γ
  have hf0U : U.col.colour f0 ≠ U.gamma := by
    rw [hU.2.2.2.1 f0,hU.1]; exact hf0
  have hfU : U.col.colour f ≠ U.gamma := by
    rw [hU.2.2.2.1 f,hU.1]; exact hf
  have hgU : U.col.colour g = U.gamma := (hU.2.2.2.2.1 g hg).trans hU.1.symm
  have hgt : ¬ U.col.Missing t U.gamma := fun h =>
    h g.symm ((U.col.symmetric g.symm).trans hgU)
  obtain ⟨W,hW,_,hstar,_,harm,_⟩ :=
    common_swap_protected R hG U hz0x hz0y hty htz f0 hf0U h0U hmy hmt hgt
  have hfW : W.col.colour f ≠ W.gamma := by rw [hstar f,hW]; exact hfU
  have hgW := strong_arm R hG W hzx htx hty ht f g hfW
  have heW : W.col.colour g = m := by rw [harm g,hgU,Equiv.swap_apply_left]
  exact U.py ((heW.symm.trans (hgW.trans hW)) ▸ hmy)

end Main7A2.AuditSpecial.NearSeven
#print axioms Main7A2.AuditSpecial.NearSeven.noncommon_low_noncommon_impossible
