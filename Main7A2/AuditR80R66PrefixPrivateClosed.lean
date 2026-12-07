import Main7A2.AuditR80R66PrefixPrivateN
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {G : SimpleGraph W} [DecidableRel G.Adj]
namespace DoubleStarTable
variable {x y s : W} (T : DoubleStarTable G x y s)

/-- Prepare a different root colour while preserving the
extra rho-vacancy at the terminal and the prefix's reserved colour. -/
theorem prefix_private_rho (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z m : Fin 7} (h : T.OneSlot z)
    {p q : W} (ep : G.Adj x p) (hps : p ≠ s)
    (eq : G.Adj x q) (hqs : q ≠ s) (hpq : p ≠ q)
    (hpriv : ¬ G.Adj y q) (hqz : T.a q = z)
    (hp : T.ReadyPrefix p z) (hqe : T.col.Missing q (T.b s))
    (hm : m ∈ T.M) (hmV : m ∉ T.Vpal) : False := by
  classical
  obtain ⟨hpa,hpz,hpref⟩ := hp
  obtain ⟨haU,haz,har⟩ := T.mem_N.mp hpa
  have hmU := T.mem_M.mp hm
  obtain ⟨d,hd,hda⟩ := exists_mem_notMem_of_card_lt_card
    (show ({T.a p}:Finset (Fin 7)).card < (T.N z).card by simp [T.N_card h])
  have hda' : d ≠ T.a p := fun he => hda (by simp [he])
  obtain ⟨hdU,hdz,hdr⟩ := T.mem_N.mp hd
  have hdm : d ≠ m := fun he => hmU (he ▸ hdU)
  have ham : T.a p ≠ m := fun he => hmU (he ▸ haU)
  have hzm : z ≠ m := fun he => hmU (he ▸ h.zmem)
  have prep : ∃ R : DoubleStarTable G x y s, T.Stable z R ∧ R.OneSlot z ∧
      R.b s = T.b s ∧ d ∉ R.Vpal ∧ R.col.Missing q (T.b s) ∧ R.ReadyPrefix p z := by
    by_cases hdV : d ∈ T.Vpal
    · obtain ⟨v,ev,hv⟩ := T.V_row hdV
      have hswap : Equiv.swap d m (T.b v) = m := by rw [hv,Equiv.swap_apply_left]
      obtain ⟨R,haR,hbR,hsR,hfix⟩ := T.transfer hc ex ey hind hdU hmU
        (h.miss d hdU hdz) hdr.symm (fun he => hmU (he ▸ h.rho))
        ev (.inl hv) (hswap.symm ▸ hmV)
      have hvs : v ≠ s := fun he => hdr (hv.symm.trans (congrArg T.b he))
      have hr : R.b s = T.b s := by rw [hbR s ey,if_neg hvs.symm]
      have hst : T.Stable z R := ⟨haR,hsR,fun w => hfix w z hdz.symm hzm⟩
      have hR := h.transfer hst (R.Vpal_card.trans T.Vpal_card.symm) (hr.symm ▸ h.rho) (hr ▸ h.rho_ne)
      have hV (c : Fin 7) (hcV : c ∉ T.Vpal) (hcm : c ≠ m) : c ∉ R.Vpal := by
        intro hbad
        obtain ⟨w,ew,hw⟩ := R.V_row hbad
        rw [hbR w ew] at hw
        by_cases hwv : w = v
        · subst w; rw [if_pos rfl,hswap] at hw
          exact hcm hw.symm
        · rw [if_neg hwv] at hw
          exact hcV (hw ▸ T.b_mem_V ew)
      refine ⟨R,hst,hR,hr,?_,(hfix q (T.b s) hdr.symm
        (fun he => hmU (he ▸ h.rho))).2 hqe,?_⟩
      · intro hdR
        obtain ⟨w,ew,hw⟩ := R.V_row hdR
        rw [hbR w ew] at hw
        by_cases hwv : w = v
        · subst w; rw [if_pos rfl,hswap] at hw
          exact hdm hw.symm
        · rw [if_neg hwv] at hw
          exact T.b_inj w v ew ev hwv (hw.trans hv.symm)
      · have hpaR := haR p ep hps
        refine ⟨R.mem_N.mpr ⟨R.a_mem_U ep hps,hpaR ▸ haz,by rw [hpaR,hr]; exact har⟩,
          (hst.2.2 p).2 hpz,?_⟩
        rcases hpref with hp' | hp'
        · have hpv : p ≠ v := fun he => hdz (hv.symm.trans ((congrArg T.b he).symm.trans hp'.2.1))
          refine .inl ⟨hp'.1,by rw [hbR p hp'.1,if_neg hpv]; exact hp'.2.1,?_⟩
          rw [hpaR]
          exact hV _ hp'.2.2 ham
        · exact .inr ⟨hp'.1,hV z hp'.2 hzm⟩
    · exact ⟨T,T.stable_refl z,h,rfl,hdV,hqe,⟨hpa,hpz,hpref⟩⟩
  obtain ⟨R,hr,hR,hrr,hvac,heR,hpR⟩ := prep
  have hdUR : d ∈ R.U := hr.U_eq.symm ▸ hdU
  let S := R.reselected s ey d (hR.miss d hdUR hdz) hvac (fun _ hn => (hn rfl).elim)
  have hs : R.Stable z S := R.stable_refl z
  have hss : S.b s = d := by simp [S,reselected]
  have hS := hR.transfer hs (S.Vpal_card.trans R.Vpal_card.symm) (hss.symm ▸ hdUR) (hss ▸ hdz)
  have hSa : S.a p = T.a p := (hs.1 p ep hps).trans (hr.1 p ep hps)
  have haS : S.a p ∈ S.N z := S.mem_N.mpr ⟨S.a_mem_U ep hps,hSa ▸ haz,
    by rw [hSa,hss]; exact hda'.symm⟩
  have heS : T.b s ∈ S.N z := S.mem_N.mpr ⟨(hr.trans hs).U_eq.symm ▸ h.rho,
    h.rho_ne,by rw [hss]; exact hdr.symm⟩
  have hmS : m ∈ S.M := S.mem_M.mpr (by rw [(hr.trans hs).U_eq]; exact hmU)
  have heVac : T.b s ∉ S.Vpal := by
    intro hbad
    obtain ⟨v,ev,hv⟩ := S.V_row hbad
    change (if v = s then d else R.b v) = T.b s at hv
    by_cases hvs : v = s
    · rw [if_pos hvs] at hv
      exact hdr hv
    · rw [if_neg hvs,← hrr] at hv
      exact R.b_inj v s ev ey hvs hv
  have hV (c : Fin 7) (hcV : c ∉ R.Vpal) (hcd : c ≠ d) : c ∉ S.Vpal := by
    intro hbad
    obtain ⟨v,ev,hv⟩ := S.V_row hbad
    change (if v = s then d else R.b v) = c at hv
    by_cases hvs : v = s
    · rw [if_pos hvs] at hv
      exact hcd hv.symm
    · rw [if_neg hvs] at hv
      exact hcV (hv ▸ R.b_mem_V ev)
  have hready : S.ReadyPrefix p z := by
    obtain ⟨_,hpzR,hpreR⟩ := hpR
    refine ⟨haS,hpzR,?_⟩
    rcases hpreR with hp' | hp'
    · refine .inl ⟨hp'.1,?_,?_⟩
      · change (if p = s then d else R.b p) = z
        rw [if_neg hps]; exact hp'.2.1
      · change R.a p ∉ S.Vpal
        exact hV _ hp'.2.2 (by rw [hr.1 p ep hps]; exact hda'.symm)
    · exact .inr ⟨hp'.1,hV z hp'.2 hdz.symm⟩
  exact S.prefix_private_N hc ex ey hind hS ep hps eq hqs hpq hpriv
    ((hs.1 q eq hqs).trans ((hr.1 q eq hqs).trans hqz)) hready heS
    heR hmS (.inl heVac) (fun he => (har (hSa.symm.trans he)).elim)

/-- A counted L-row and a flexible private Q_z cannot coexist. -/
theorem counted_L_private_Z_impossible (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z : Fin 7} (h : T.OneSlot z)
    {p q : W} (ep : G.Adj x p) (hps : p ≠ s)
    (eq : G.Adj x q) (hqs : q ≠ s) (hpriv : ¬ G.Adj y q)
    (hpq : p ≠ q) (haz : T.a p ≠ z) (hqz : T.a q = z)
    (hp : T.Counted p) (hq : T.Counted q) : False := by
  obtain ⟨S,hS,hfix,hready,m,hm,hmV⟩ := T.prepare_prefix hc ex ey hind h ep hps haz hp
  have hqzS : S.a q = z := (hfix q eq hqs).trans hqz
  have hqS : S.Counted q := (T.counted_iff eq hqs).1 hq
  rcases hqS with hq' | ⟨_,e,he,hem⟩
  · exact hpriv hq'
  have hez : e ≠ z := fun h' => he (h'.trans hqzS.symm)
  by_cases heU : e ∈ S.U
  · by_cases her : e = S.b s
    · exact S.prefix_private_rho hc ex ey hind hS ep hps eq hqs hpq hpriv hqzS hready (her ▸ hem) hm hmV
    · exact S.prefix_private_N hc ex ey hind hS ep hps eq hqs hpq hpriv hqzS hready
        (S.mem_N.mpr ⟨heU,hez,her⟩) hem hm (.inr hmV) (fun _ => hmV)
  · obtain ⟨hpa,hpz,hpref⟩ := hready
    obtain ⟨haU,haz',har⟩ := S.mem_N.mp hpa
    exact S.prefix_terminal hc ex ey hind ep hps eq hqs hpq hqzS hpz hem heU
      (hS.miss _ haU haz') har hpref (fun he => (hpriv he).elim)

end DoubleStarTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.DoubleStarTable.prefix_private_rho
#print axioms Main7A2.AuditSpecial.DoubleStarTable.counted_L_private_Z_impossible
