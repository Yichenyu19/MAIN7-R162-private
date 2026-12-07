import Main7A2.AuditR79R66RootPreparation
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {G : SimpleGraph W} [DecidableRel G.Adj]
namespace DoubleStarTable
variable {x y s : W} (T : DoubleStarTable G x y s)

/-- Change the x-label at a single physical row. -/
def reselectX (p : W) (ep : G.Adj x p) (hps : p ≠ s) (d : Fin 7)
    (hd : T.col.Missing p d) (hn : d ∉ T.U)
    (hcompat : G.Adj y p → d ≠ T.b p) :
    DoubleStarTable G x y s where
  col := T.col
  a := fun v => if v = p then d else T.a v
  b := T.b
  a_missing := by
    intro v ev hv
    by_cases he : v = p
    · subst v; simpa using hd
    · simpa [he] using T.a_missing v ev hv
  b_missing := T.b_missing
  a_inj := by
    intro v w ev ew hv hw hne
    by_cases hvp : v = p
    · subst v
      intro he
      exact hn (show d ∈ T.U from (by simpa [hne.symm] using he : d = T.a w).symm ▸ T.a_mem_U ew hw)
    · by_cases hwp : w = p
      · subst w
        intro he
        exact hn (show d ∈ T.U from (by simpa [hvp] using he : T.a v = d) ▸ T.a_mem_U ev hv)
      · simpa [hvp,hwp] using T.a_inj v w ev ew hv hw hne
  b_inj := T.b_inj
  compatible := by
    intro v ev ew hv
    by_cases h : v = p
    · subst v; simpa using hcompat ew
    · simpa [h] using T.compatible v ev ew hv

theorem reselectX_frees {p : W} (ep : G.Adj x p) (hps : p ≠ s) (d : Fin 7)
    (hd : T.col.Missing p d) (hn : d ∉ T.U)
    (hcompat : G.Adj y p → d ≠ T.b p) :
    T.a p ∉ (T.reselectX p ep hps d hd hn hcompat).U := by
  classical
  intro h
  obtain ⟨v,ev,hvs,he⟩ := (T.reselectX p ep hps d hd hn hcompat).U_row h
  change (if v = p then d else T.a v) = T.a p at he
  by_cases hv : v = p
  · rw [if_pos hv] at he
    exact hn (he.symm ▸ T.a_mem_U ep hps)
  · rw [if_neg hv] at he
    exact T.a_inj v p ev ep hvs hps hv he

/-- Simultaneously interchange the two labels at a common row.
Each becomes unused at the other owner, so the row is still legal. -/
def swapRow (p : W) (ep : G.Adj x p) (eyp : G.Adj y p) (hps : p ≠ s)
    (ha : T.a p ∉ T.Vpal) (hb : T.b p ∉ T.U) :
    DoubleStarTable G x y s where
  col := T.col
  a := fun v => if v = p then T.b p else T.a v
  b := fun v => if v = p then T.a p else T.b v
  a_missing := by
    intro v ev hv
    by_cases he : v = p
    · subst v; simpa using T.b_missing p eyp
    · simpa [he] using T.a_missing v ev hv
  b_missing := by
    intro v ev
    by_cases he : v = p
    · subst v; simpa using T.a_missing p ep hps
    · simpa [he] using T.b_missing v ev
  a_inj := by
    intro v w ev ew hv hw hne
    by_cases hvp : v = p
    · subst v
      intro he
      exact hb (show T.b p ∈ T.U from (by simpa [hne.symm] using he : T.b p = T.a w).symm ▸ T.a_mem_U ew hw)
    · by_cases hwp : w = p
      · subst w
        intro he
        exact hb (show T.b p ∈ T.U from (by simpa [hvp] using he : T.a v = T.b p) ▸ T.a_mem_U ev hv)
      · simpa [hvp,hwp] using T.a_inj v w ev ew hv hw hne
  b_inj := by
    intro v w ev ew hne
    by_cases hvp : v = p
    · subst v
      intro he
      exact ha (show T.a p ∈ T.Vpal from (by simpa [hne.symm] using he : T.a p = T.b w).symm ▸ T.b_mem_V ew)
    · by_cases hwp : w = p
      · subst w
        intro he
        exact ha (show T.a p ∈ T.Vpal from (by simpa [hvp] using he : T.b v = T.a p) ▸ T.b_mem_V ev)
      · simpa [hvp,hwp] using T.b_inj v w ev ew hne
  compatible := by
    intro v ev ew hv
    by_cases h : v = p
    · subst v; simpa using (T.compatible p ep eyp hps).symm
    · simpa [h] using T.compatible v ev ew hv

theorem swapRow_frees {p : W} (ep : G.Adj x p) (eyp : G.Adj y p) (hps : p ≠ s)
    (ha : T.a p ∉ T.Vpal) (hb : T.b p ∉ T.U) :
    T.a p ∉ (T.swapRow p ep eyp hps ha hb).U := by
  classical
  intro h
  obtain ⟨v,ev,hvs,he⟩ := (T.swapRow p ep eyp hps ha hb).U_row h
  change (if v = p then T.b p else T.a v) = T.a p at he
  by_cases hv : v = p
  · rw [if_pos hv] at he
    exact T.compatible p ep eyp hps he.symm
  · rw [if_neg hv] at he
    exact T.a_inj v p ev ep hvs hps hv he

/-- R66 terminal restoration without a prefix: a private L-row
cannot miss an M-colour if its label is different from rho. -/
theorem private_terminal (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {p : W} (ep : G.Adj x p) (hps : p ≠ s)
    (hp : ¬ G.Adj y p) (hs : T.col.Missing s (T.a p))
    (hr : T.a p ≠ T.b s) {m : Fin 7} (hm : m ∉ T.U)
    (hpm : T.col.Missing p m) : False := by
  let S := T.reselectX p ep hps m hpm hm (fun h => (hp h).elim)
  have hf := T.reselectX_frees ep hps m hpm hm (fun h => (hp h).elim)
  exact hc.no_seven_colour (S.restore ex ey hind (T.a p) hs hf hr)

/-- R66 common terminal without a prefix. If the x label is vacant
at y, a common row with an M-head restores the original graph. -/
theorem common_terminal (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {p : W} (ep : G.Adj x p) (eyp : G.Adj y p)
    (hps : p ≠ s) (hs : T.col.Missing s (T.a p))
    (ha : T.a p ∉ T.Vpal) (hb : T.b p ∉ T.U) : False := by
  classical
  let S := T.swapRow p ep eyp hps ha hb
  have hf := T.swapRow_frees ep eyp hps ha hb
  have hr : T.a p ≠ S.b s := by
    change T.a p ≠ (if s = p then T.a p else T.b s)
    rw [if_neg hps.symm]
    exact fun h => ha (h.symm ▸ T.b_mem_V ey)
  exact hc.no_seven_colour (S.restore ex ey hind (T.a p) hs hf hr)

end DoubleStarTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.DoubleStarTable.private_terminal
#print axioms Main7A2.AuditSpecial.DoubleStarTable.common_terminal
