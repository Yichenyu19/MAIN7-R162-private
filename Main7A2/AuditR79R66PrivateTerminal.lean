import Main7A2.AuditR79R66CommonTerminal
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
open NearOrbit
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {G : SimpleGraph W} [DecidableRel G.Adj]
namespace DoubleStarTable
variable {x y s : W} (T : DoubleStarTable G x y s)

/-- A private terminal with a second missing N-colour restores
even when its own x-label is not vacant at y. -/
theorem private_N_terminal (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z e m : Fin 7} (h : T.OneSlot z)
    {p : W} (ep : G.Adj x p) (hps : p ≠ s) (hp : ¬ G.Adj y p)
    (ha : T.a p ∈ T.N z) (he : e ∈ T.N z) (hea : e ≠ T.a p)
    (hem : T.col.Missing p e) (hm : m ∈ T.M)
    (hv : e ∉ T.Vpal ∨ m ∉ T.Vpal) : False := by
  classical
  obtain ⟨heU,hez,her⟩ := T.mem_N.mp he
  obtain ⟨haU,haz,har⟩ := T.mem_N.mp ha
  have hmU := T.mem_M.mp hm
  have hsr := h.miss e heU hez
  have hsm := T.unassigned_present hc ex ey hind hmU (fun he => hmU (he.symm ▸ h.rho))
  have hrm : T.b s ≠ m := fun he => hmU (he ▸ h.rho)
  by_cases hpm : T.col.Missing p m
  · exact T.private_terminal hc ex ey hind ep hps hp (h.miss _ haU haz) har hmU hpm
  obtain ⟨q,eq,hqs,hqn⟩ := T.U_row heU
  have hpq : p ≠ q := fun h' => hea ((congrArg T.a h').trans hqn).symm
  have hqm : T.col.Missing q e := hqn ▸ T.a_missing q eq hqs
  have hsep : ¬ (T.col.twoColour e m).Reachable p q ∨
      ¬ (T.col.twoColour e m).Reachable p s := by
    by_cases hq : T.col.Missing q m
    · exact .inl (fun hl => hpq (isolated_of_two_missing T.col hqm hq hl.symm))
    · by_cases hl : (T.col.twoColour e m).Reachable p q
      · exact .inr (T.col.three_kempe_ends_separate hpq hps hqs
          (endpoint_of_missing_present T.col hem hpm)
          (endpoint_of_missing_present T.col hqm hq)
          (endpoint_of_missing_present T.col hsr hsm) hl)
      · exact .inl hl
  obtain ⟨hq,hs⟩ := T.exchange_avoids hc ex ey hind eq hqs hqn hmU hsr her.symm hrm hv hsep
  let S := T.exchanged e m p (.inr hmU) hv
  have hmS := T.exchanged_unused_of_not_reached eq hqs hqn hmU hv hq
  have hpa : S.a p = T.a p := T.other_a_fixed eq hqs hqn ep hps hpq hmU
  have hsb : S.b s = T.b s := T.moved_fixed her.symm hrm
  have hpM : S.col.Missing p m :=
    (T.col.missing_kempeSwap e m m p p SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hem)
  have hsa : S.col.Missing s (S.a p) := by
    rw [hpa]
    exact (T.col.missing_kempeSwap_of_not_reachable e m _ p s hs).2 (h.miss _ haU haz)
  exact S.private_terminal hc ex ey hind ep hps hp hsa
    (by rw [hpa,hsb]; exact har) hmS hpM

/-- When the extra vacancy is rho, vacate another L-position by a
single physical slide, then pivot ys. This keeps the extra vacancy
at the private row, and leaves rho vacant at y. -/
theorem private_rho_terminal (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z m : Fin 7} (h : T.OneSlot z)
    {p : W} (ep : G.Adj x p) (hps : p ≠ s) (hp : ¬ G.Adj y p)
    (ha : T.a p ∈ T.N z) (he : T.col.Missing p (T.b s))
    (hm : m ∈ T.M) (hmV : m ∉ T.Vpal) : False := by
  classical
  obtain ⟨d,hd,hda⟩ := exists_mem_notMem_of_card_lt_card
    (show ({T.a p}:Finset (Fin 7)).card < (T.N z).card by simp [T.N_card h])
  have hda' : d ≠ T.a p := fun he => hda (by simp [he])
  have prep : ∃ R : DoubleStarTable G x y s,
      T.Stable z R ∧ R.OneSlot z ∧ R.b s = T.b s ∧
      d ∉ R.Vpal ∧ R.col.Missing p (T.b s) := by
    by_cases hdV : d ∈ T.Vpal
    · obtain ⟨v,ev,hv⟩ := T.V_row hdV
      have hs : Equiv.swap d m (T.b v) = m := by rw [hv,Equiv.swap_apply_left]
      obtain ⟨R,haR,hbR,hsR,hfix⟩ := T.transfer hc ex ey hind
        (T.mem_N.mp hd).1 (T.mem_M.mp hm) (h.miss d (T.mem_N.mp hd).1 (T.mem_N.mp hd).2.1)
        (T.mem_N.mp hd).2.2.symm (fun he => (T.mem_M.mp hm) (he ▸ h.rho))
        ev (.inl hv) (hs.symm ▸ hmV)
      have hdm : d ≠ m := fun he => (T.mem_M.mp hm) (he ▸ (T.mem_N.mp hd).1)
      have hvs : v ≠ s := fun he => (T.mem_N.mp hd).2.2 (hv.symm.trans (congrArg T.b he))
      have hr : R.b s = T.b s := by rw [hbR s ey,if_neg hvs.symm]
      have hst : T.Stable z R := ⟨haR,hsR,fun w => hfix w z
        (T.mem_N.mp hd).2.1.symm (fun he => (T.mem_M.mp hm) (he.symm ▸ h.zmem))⟩
      have hR := h.transfer hst (R.Vpal_card.trans T.Vpal_card.symm) (hr.symm ▸ h.rho) (hr ▸ h.rho_ne)
      refine ⟨R,hst,hR,hr,?_,(hfix p (T.b s) (T.mem_N.mp hd).2.2.symm
        (fun he => (T.mem_M.mp hm) (he ▸ h.rho))).2 he⟩
      intro hdR
      obtain ⟨w,ew,hw⟩ := R.V_row hdR
      rw [hbR w ew] at hw
      by_cases hwv : w = v
      · subst w; rw [if_pos rfl,hs] at hw
        exact hdm hw.symm
      · rw [if_neg hwv] at hw
        exact T.b_inj w v ew ev hwv (hw.trans hv.symm)
    · exact ⟨T,T.stable_refl z,h,rfl,hdV,he⟩
  obtain ⟨R,hr,hR,hrr,hvac,heR⟩ := prep
  have hdU : d ∈ R.U := hr.U_eq.symm ▸ (T.mem_N.mp hd).1
  have hdz := (T.mem_N.mp hd).2.1
  let S := R.reselected s ey d (hR.miss d hdU hdz) hvac (fun _ hn => (hn rfl).elim)
  have hs : R.Stable z S := R.stable_refl z
  have hss : S.b s = d := by simp [S,reselected]
  have hS := hR.transfer hs (S.Vpal_card.trans R.Vpal_card.symm) (hss.symm ▸ hdU) (hss ▸ hdz)
  have hSa : S.a p = T.a p := (hs.1 p ep hps).trans (hr.1 p ep hps)
  have haS : S.a p ∈ S.N z := S.mem_N.mpr ⟨S.a_mem_U ep hps,hSa ▸ (T.mem_N.mp ha).2.1,
    by rw [hSa,hss]; exact hda'.symm⟩
  have heS : T.b s ∈ S.N z := S.mem_N.mpr ⟨(hr.trans hs).U_eq.symm ▸ h.rho,
    h.rho_ne,by rw [hss]; exact (T.mem_N.mp hd).2.2.symm⟩
  have hmS : m ∈ S.M := S.mem_M.mpr (by rw [(hr.trans hs).U_eq]; exact T.mem_M.mp hm)
  have heVac : T.b s ∉ S.Vpal := by
    intro hbad
    obtain ⟨v,ev,hv⟩ := S.V_row hbad
    change (if v = s then d else R.b v) = T.b s at hv
    by_cases hvs : v = s
    · rw [if_pos hvs] at hv
      exact (T.mem_N.mp hd).2.2 hv
    · rw [if_neg hvs,← hrr] at hv
      exact R.b_inj v s ev ey hvs hv
  exact S.private_N_terminal hc ex ey hind hS ep hps hp haS heS
    (by rw [hSa]; exact (T.mem_N.mp ha).2.2.symm) heR hmS (.inl heVac)

end DoubleStarTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.DoubleStarTable.private_N_terminal
#print axioms Main7A2.AuditSpecial.DoubleStarTable.private_rho_terminal
