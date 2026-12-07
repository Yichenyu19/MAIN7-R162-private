import Main7A2.AuditR80R66ClearZ
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {G : SimpleGraph W} [DecidableRel G.Adj]
namespace DoubleStarTable
variable {x y s : W} (T : DoubleStarTable G x y s)

/-- A real two-row restoration path p -> Q_z -> M. Both labels
on each common row are shifted simultaneously. -/
theorem prefix_terminal (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {p q : W}
    (ep : G.Adj x p) (hps : p ≠ s) (eq : G.Adj x q) (hqs : q ≠ s)
    (hpq : p ≠ q) {z m : Fin 7} (hqz : T.a q = z)
    (hpz : T.col.Missing p z) (hqm : T.col.Missing q m)
    (hmU : m ∉ T.U) (hsa : T.col.Missing s (T.a p)) (har : T.a p ≠ T.b s)
    (hprefix : (G.Adj y p ∧ T.b p = z ∧ T.a p ∉ T.Vpal) ∨
      (¬ G.Adj y p ∧ z ∉ T.Vpal))
    (hterm : G.Adj y q → T.b q = m) : False := by
  classical
  have hpaU := T.a_mem_U ep hps
  have hzU : z ∈ T.U := hqz ▸ T.a_mem_U eq hqs
  have haz : T.a p ≠ z := fun he => T.a_inj p q ep eq hps hqs hpq (he.trans hqz.symm)
  have hzm : z ≠ m := fun he => hmU (he ▸ hzU)
  have ham : T.a p ≠ m := fun he => hmU (he ▸ hpaU)
  have hYa (v : W) (ev : G.Adj y v) (hpv : G.Adj y p) : T.b v ≠ T.a p := by
    rcases hprefix with h | h
    · exact fun he => h.2.2 (he ▸ T.b_mem_V ev)
    · exact (h.1 hpv).elim
  have hYz (v : W) (ev : G.Adj y v) (hvp : v ≠ p) : T.b v ≠ z := by
    rcases hprefix with h | h
    · exact fun he => T.b_inj v p ev h.1 hvp (he.trans h.2.1.symm)
    · exact fun he => h.2 (he ▸ T.b_mem_V ev)
  let A (v : W) := if v = p then z else if v = q then m else T.a v
  let B (v : W) := if v = p then T.a p else if v = q then z else T.b v
  have hAp : A p = z := by simp [A]
  have hAq : A q = m := by simp [A,hpq.symm]
  have hAother (v : W) (hv : v ≠ p) (hw : v ≠ q) : A v = T.a v := by simp [A,hv,hw]
  have hBp : B p = T.a p := by simp [B]
  have hBq : B q = z := by simp [B,hpq.symm]
  have hBother (v : W) (hv : v ≠ p) (hw : v ≠ q) : B v = T.b v := by simp [B,hv,hw]
  have hAinj (v w : W) (ev : G.Adj x v) (ew : G.Adj x w)
      (hvs : v ≠ s) (hws : w ≠ s) (hne : v ≠ w) : A v ≠ A w := by
    by_cases hvp : v = p
    · subst v
      rw [hAp]
      by_cases hwq : w = q
      · subst w; rw [hAq]; exact hzm
      · rw [hAother w hne.symm hwq]
        exact fun he => T.a_inj w q ew eq hws hqs hwq (he.symm.trans hqz.symm)
    · by_cases hvq : v = q
      · subst v
        rw [hAq]
        by_cases hwp : w = p
        · subst w; rw [hAp]; exact hzm.symm
        · rw [hAother w hwp hne.symm]
          exact fun he => hmU (he.symm ▸ T.a_mem_U ew hws)
      · rw [hAother v hvp hvq]
        by_cases hwp : w = p
        · subst w; rw [hAp]
          exact fun he => T.a_inj v q ev eq hvs hqs hvq (he.trans hqz.symm)
        · by_cases hwq : w = q
          · subst w; rw [hAq]
            exact fun he => hmU (he ▸ T.a_mem_U ev hvs)
          · rw [hAother w hwp hwq]; exact T.a_inj v w ev ew hvs hws hne
  have hBinj (v w : W) (ev : G.Adj y v) (ew : G.Adj y w) (hne : v ≠ w) : B v ≠ B w := by
    by_cases hvp : v = p
    · subst v
      rw [hBp]
      by_cases hwq : w = q
      · subst w; rw [hBq]; exact haz
      · rw [hBother w hne.symm hwq]; exact (hYa w ew ev).symm
    · by_cases hvq : v = q
      · subst v
        rw [hBq]
        by_cases hwp : w = p
        · subst w; rw [hBp]; exact haz.symm
        · rw [hBother w hwp hne.symm]; exact (hYz w ew hwp).symm
      · rw [hBother v hvp hvq]
        by_cases hwp : w = p
        · subst w; rw [hBp]; exact hYa v ev ew
        · by_cases hwq : w = q
          · subst w; rw [hBq]; exact hYz v ev hvp
          · rw [hBother w hwp hwq]; exact T.b_inj v w ev ew hne
  let S : DoubleStarTable G x y s :=
    { col := T.col
      a := A
      b := B
      a_missing := by
        intro v ev hvs
        by_cases hvp : v = p
        · subst v; rw [hAp]; exact hpz
        · by_cases hvq : v = q
          · subst v; rw [hAq]; exact hqm
          · rw [hAother v hvp hvq]; exact T.a_missing v ev hvs
      b_missing := by
        intro v ev
        by_cases hvp : v = p
        · subst v; rw [hBp]; exact T.a_missing p ep hps
        · by_cases hvq : v = q
          · subst v; rw [hBq,← hqz]; exact T.a_missing q eq hqs
          · rw [hBother v hvp hvq]; exact T.b_missing v ev
      a_inj := hAinj
      b_inj := hBinj
      compatible := by
        intro v ev ew hv
        by_cases hvp : v = p
        · subst v; rw [hAp,hBp]; exact haz.symm
        · by_cases hvq : v = q
          · subst v; rw [hAq,hBq]; exact hzm.symm
          · rw [hAother v hvp hvq,hBother v hvp hvq]; exact T.compatible v ev ew hv }
  have hf : T.a p ∉ S.U := by
    intro hbad
    obtain ⟨v,ev,hvs,hv⟩ := S.U_row hbad
    change A v = T.a p at hv
    by_cases hvp : v = p
    · subst v; rw [hAp] at hv; exact haz hv.symm
    · by_cases hvq : v = q
      · subst v; rw [hAq] at hv; exact ham hv.symm
      · rw [hAother v hvp hvq] at hv; exact T.a_inj v p ev ep hvs hps hvp hv
  have hsb : S.b s = T.b s := hBother s hps.symm hqs.symm
  exact hc.no_seven_colour (S.restore ex ey hind (T.a p) hsa hf (by rw [hsb]; exact har))

end DoubleStarTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.DoubleStarTable.prefix_terminal
