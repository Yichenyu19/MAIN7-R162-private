import Main7A2.AuditR80R66PrivateZLock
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

/-- Clear z at the second owner in the presence of a private
flexible L-row. The exchange at the z-token cannot reach the
locked path, including its Q_z endpoint. -/
theorem clear_z_with_private (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z m : Fin 7} (h : T.OneSlot z)
    {p : W} (ep : G.Adj x p) (hps : p ≠ s) (hp : ¬ G.Adj y p)
    (ha : T.a p ∈ T.N z) (hpz : T.col.Missing p z)
    (hm : m ∈ T.M) (hmV : m ∉ T.Vpal) :
    ∃ S : DoubleStarTable G x y s, S.OneSlot z ∧ S.b s = T.b s ∧
      (∀ v, G.Adj x v → v ≠ s → S.a v = T.a v) ∧
      S.col.Missing p z ∧ z ∉ S.Vpal := by
  classical
  by_cases hzV : z ∈ T.Vpal
  · obtain ⟨q,eq,hqs,hqz⟩ := T.U_row h.zmem
    obtain ⟨w,ew,hwz⟩ := T.V_row hzV
    have hws : w ≠ s := fun he => h.rho_ne ((congrArg T.b he).symm.trans hwz)
    have hwp : w ≠ p := fun he => hp (he ▸ ew)
    have hwq : w ≠ q := by
      intro he
      subst w
      exact T.compatible q eq ew hqs (hqz.trans hwz.symm)
    have hpq : p ≠ q := fun he => (T.mem_N.mp ha).2.1 ((congrArg T.a he).trans hqz)
    obtain ⟨hpm,hqm,hpqL⟩ := T.private_z_path hc ex ey hind h ep hps hp ha hpz eq hqs hqz hm hmV
    have hqM : T.col.Missing q z := hqz ▸ T.a_missing q eq hqs
    have hwM : T.col.Missing w z := hwz ▸ T.b_missing w ew
    have haway : ¬ (T.col.twoColour z m).Reachable w q := by
      by_cases hwm : T.col.Missing w m
      · exact fun hl => hwq (isolated_of_two_missing T.col hwM hwm hl).symm
      · intro hl
        exact T.col.three_kempe_ends_separate hwq.symm hpq.symm hwp
          (endpoint_of_missing_present T.col hqM hqm)
          (endpoint_of_missing_present T.col hwM hwm)
          (endpoint_of_missing_present T.col hpz hpm) hl.symm hpqL.symm
    have hawayp : ¬ (T.col.twoColour z m).Reachable w p := fun hl => haway (hl.trans hpqL)
    have hmU := T.mem_M.mp hm
    let S := T.exchanged z m w (.inr hmU) (.inr hmV)
    have haFix (v : W) (ev : G.Adj x v) (hvs : v ≠ s) : S.a v = T.a v := by
      change T.moved z m w T.a v = T.a v
      by_cases hvq : v = q
      · subst v; simp [moved,haway]
      · exact T.other_a_fixed eq hqs hqz ev hvs hvq hmU
    have hU : S.U = T.U := by
      ext c
      constructor
      · intro hc'
        obtain ⟨v,ev,hvs,hv⟩ := S.U_row hc'
        exact ((haFix v ev hvs).symm.trans hv) ▸ T.a_mem_U ev hvs
      · intro hc'
        obtain ⟨v,ev,hvs,hv⟩ := T.U_row hc'
        exact ((haFix v ev hvs).trans hv) ▸ S.a_mem_U ev hvs
    have hsb : S.b s = T.b s := T.moved_fixed h.rho_ne (fun he => hmU (he ▸ h.rho))
    have hslot : S.OneSlot z := by
      refine ⟨by rw [hU,h.leftCard],S.Vpal_card.trans (T.Vpal_card.symm.trans h.rightCard),
        hU.symm ▸ h.zmem,hsb.symm ▸ (hU.symm ▸ h.rho),hsb ▸ h.rho_ne,?_⟩
      intro c hcU hcz
      have hcT : c ∈ T.U := hU ▸ hcU
      exact (AuditReceiver.kempe_missing_fixed_iff T.col z m c w s hcz
        (fun he => hmU (he ▸ hcT))).2 (h.miss c hcT hcz)
    refine ⟨S,hslot,hsb,haFix,
      (T.col.missing_kempeSwap_of_not_reachable z m z w p hawayp).2 hpz,?_⟩
    intro hbad
    obtain ⟨v,ev,hv⟩ := S.V_row hbad
    change T.moved z m w T.b v = z at hv
    by_cases hvw : v = w
    · subst v
      rw [moved,if_pos SimpleGraph.Reachable.rfl,hwz,Equiv.swap_apply_left] at hv
      exact hmU (hv.symm ▸ h.zmem)
    · have hvz : T.b v ≠ z := fun he => T.b_inj v w ev ew hvw (he.trans hwz.symm)
      have hvm : T.b v ≠ m := fun he => hmV (he ▸ T.b_mem_V ev)
      exact hvz ((T.moved_fixed (z := w) hvz hvm).symm.trans hv)
  · exact ⟨T,h,rfl,fun _ _ _ => rfl,hpz,hzV⟩

/-- A flexible private L-row and a common L-row cannot coexist. -/
theorem mixed_L_impossible (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z : Fin 7} (h : T.OneSlot z)
    {p r : W} (ep : G.Adj x p) (hps : p ≠ s) (hp : ¬ G.Adj y p)
    (er : G.Adj x r) (eyr : G.Adj y r) (hrs : r ≠ s)
    (hpz : T.a p ≠ z) (hrz : T.a r ≠ z) (hpM : T.col.Missing p z) : False := by
  classical
  obtain ⟨R,hr,hR,hrho,_⟩ := T.rho_away hc ex ey hind h (a := T.a p)
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < R.M.card by rw [R.M_card hR]; decide)
  obtain ⟨S,hs,hS,hmV⟩ := R.free_active hc ex ey hind hR (mem_union_right _ hm)
  have hst := hr.trans hs.1
  have hpa := hst.1 p ep hps
  have haS : S.a p ∈ S.N z := S.mem_N.mpr ⟨S.a_mem_U ep hps,hpa ▸ hpz,
    by rw [hpa,hs.2.1]; exact hrho.symm⟩
  have hmS : m ∈ S.M := by rw [hs.M_eq]; exact hm
  obtain ⟨F,hF,_,hf,_,hzV⟩ := S.clear_z_with_private hc ex ey hind hS ep hps hp haS
    ((hst.2.2 p).2 hpM) hmS hmV
  have hFrz : F.a r ≠ z := (hf r er hrs).trans (hst.1 r er hrs) ▸ hrz
  exact hzV ((F.common_L_head_z hc ex ey hind hF er eyr hrs hFrz) ▸ F.b_mem_V eyr)

end DoubleStarTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.DoubleStarTable.clear_z_with_private
#print axioms Main7A2.AuditSpecial.DoubleStarTable.mixed_L_impossible
