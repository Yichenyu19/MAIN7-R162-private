import Main7A2.AuditR80R66PrefixCommonClosed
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

theorem exchanged_vacancy {e m c : Fin 7} {q : W}
    (ha : e ∉ T.U ∨ m ∉ T.U) (hb : e ∉ T.Vpal ∨ m ∉ T.Vpal)
    (hc : c ∉ T.Vpal) (hcm : c ≠ m) (hce : c = e → m ∉ T.Vpal) :
    c ∉ (T.exchanged e m q ha hb).Vpal := by
  classical
  intro hbad
  obtain ⟨v,ev,hv⟩ := (T.exchanged e m q ha hb).V_row hbad
  change T.moved e m q T.b v = c at hv
  unfold moved at hv
  split_ifs at hv with h
  · by_cases he : T.b v = e
    · rw [he,Equiv.swap_apply_left] at hv
      exact hcm hv.symm
    · by_cases hm : T.b v = m
      · rw [hm,Equiv.swap_apply_right] at hv
        exact hce hv.symm (hm ▸ T.b_mem_V ev)
      · rw [Equiv.swap_apply_of_ne_of_ne he hm] at hv
        exact hc (hv ▸ T.b_mem_V ev)
  · exact hc (hv ▸ T.b_mem_V ev)

/-- An extra missing N-colour at the private terminal Q_z is
enough after a prepared prefix. The prefix's reserved y-vacancy
is not consumed by this exchange. -/
theorem prefix_private_N (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z e m : Fin 7} (h : T.OneSlot z)
    {p q : W} (ep : G.Adj x p) (hps : p ≠ s)
    (eq : G.Adj x q) (hqs : q ≠ s) (hpq : p ≠ q)
    (hpriv : ¬ G.Adj y q) (hqz : T.a q = z)
    (hp : T.ReadyPrefix p z) (he : e ∈ T.N z)
    (hqe : T.col.Missing q e) (hm : m ∈ T.M)
    (hv : e ∉ T.Vpal ∨ m ∉ T.Vpal)
    (hreserve : T.a p = e → m ∉ T.Vpal) : False := by
  classical
  obtain ⟨hpa,hpz,hpref⟩ := hp
  obtain ⟨haU,haz,har⟩ := T.mem_N.mp hpa
  obtain ⟨heU,hez,her⟩ := T.mem_N.mp he
  have hmU := T.mem_M.mp hm
  have hsr := h.miss e heU hez
  have hsm := T.unassigned_present hc ex ey hind hmU (fun he => hmU (he.symm ▸ h.rho))
  have hrm : T.b s ≠ m := fun he => hmU (he ▸ h.rho)
  by_cases hqm : T.col.Missing q m
  · exact T.prefix_terminal hc ex ey hind ep hps eq hqs hpq hqz hpz hqm hmU
      (h.miss _ haU haz) har hpref (fun h' => (hpriv h').elim)
  obtain ⟨r,er,hrs,hrE⟩ := T.U_row heU
  have hqr : q ≠ r := fun he' => hez (hrE.symm.trans ((congrArg T.a he').symm.trans hqz))
  have hre : T.col.Missing r e := hrE ▸ T.a_missing r er hrs
  have hsep : ¬ (T.col.twoColour e m).Reachable q r ∨
      ¬ (T.col.twoColour e m).Reachable q s := by
    by_cases hr : T.col.Missing r m
    · exact .inl (fun hl => hqr (isolated_of_two_missing T.col hre hr hl.symm))
    · by_cases hl : (T.col.twoColour e m).Reachable q r
      · exact .inr (T.col.three_kempe_ends_separate hqr hqs hrs
          (endpoint_of_missing_present T.col hqe hqm)
          (endpoint_of_missing_present T.col hre hr)
          (endpoint_of_missing_present T.col hsr hsm) hl)
      · exact .inl hl
  obtain ⟨hr,hs⟩ := T.exchange_avoids hc ex ey hind er hrs hrE hmU hsr her.symm hrm hv hsep
  let S := T.exchanged e m q (.inr hmU) hv
  have hmS := T.exchanged_unused_of_not_reached er hrs hrE hmU hv hr
  have hfix (v : W) (ev : G.Adj x v) (hvs : v ≠ s) : S.a v = T.a v := by
    change T.moved e m q T.a v = T.a v
    by_cases hvr : v = r
    · subst v; simp [moved,hr]
    · exact T.other_a_fixed er hrs hrE ev hvs hvr hmU
  have hsb : S.b s = T.b s := T.moved_fixed her.symm hrm
  have hqm' : S.col.Missing q m :=
    (T.col.missing_kempeSwap e m m q q SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hqe)
  have hzm : z ≠ m := fun he => hmU (he.symm ▸ h.zmem)
  have hpz' : S.col.Missing p z :=
    (AuditReceiver.kempe_missing_fixed_iff T.col e m z q p hez.symm hzm).2 hpz
  have hsa : S.col.Missing s (S.a p) := by
    rw [hfix p ep hps]
    exact (T.col.missing_kempeSwap_of_not_reachable e m _ q s hs).2 (h.miss _ haU haz)
  have hprefix' : (G.Adj y p ∧ S.b p = z ∧ S.a p ∉ S.Vpal) ∨
      (¬ G.Adj y p ∧ z ∉ S.Vpal) := by
    rcases hpref with hp' | hp'
    · refine .inl ⟨hp'.1,?_,?_⟩
      · exact (T.moved_fixed (z := q) (hp'.2.1.trans_ne hez.symm)
          (hp'.2.1.trans_ne hzm)).trans hp'.2.1
      · rw [hfix p ep hps]
        exact T.exchanged_vacancy (.inr hmU) hv hp'.2.2
          (fun he => hmU (he ▸ haU)) hreserve
    · exact .inr ⟨hp'.1,T.exchanged_vacancy (.inr hmU) hv hp'.2 hzm
        (fun he => (hez he.symm).elim)⟩
  exact S.prefix_terminal hc ex ey hind ep hps eq hqs hpq
    ((hfix q eq hqs).trans hqz) hpz' hqm' hmS hsa
    (by rw [hfix p ep hps,hsb]; exact har) hprefix' (fun he => (hpriv he).elim)

end DoubleStarTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.DoubleStarTable.exchanged_vacancy
#print axioms Main7A2.AuditSpecial.DoubleStarTable.prefix_private_N
