import Main7A2.AuditR79R66PrivateRigid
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

/-- The final locked path of R66 lem:joint, with a real private
L-row and a vacant M-position. -/
theorem private_z_path (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z m : Fin 7} (h : T.OneSlot z)
    {p q : W} (ep : G.Adj x p) (hps : p ≠ s) (hp : ¬ G.Adj y p)
    (ha : T.a p ∈ T.N z) (hpz : T.col.Missing p z)
    (eq : G.Adj x q) (hqs : q ≠ s) (hqz : T.a q = z)
    (hm : m ∈ T.M) (hmV : m ∉ T.Vpal) :
    ¬ T.col.Missing p m ∧ ¬ T.col.Missing q m ∧
      (T.col.twoColour z m).Reachable p q := by
  classical
  obtain ⟨haU,haz,har⟩ := T.mem_N.mp ha
  have hmU := T.mem_M.mp hm
  have hpq : p ≠ q := fun he => haz ((congrArg T.a he).trans hqz)
  have hpm : ¬ T.col.Missing p m := fun hh =>
    T.private_terminal hc ex ey hind ep hps hp (h.miss _ haU haz) har hmU hh
  have hl : (T.col.twoColour z m).Reachable p q := by
    by_contra hn
    let S := T.exchanged z m p (.inr hmU) (.inr hmV)
    have hmu := T.exchanged_unused_of_not_reached eq hqs hqz hmU (.inr hmV) hn
    have hpa : S.a p = T.a p := T.other_a_fixed eq hqs hqz ep hps hpq hmU
    have hsb : S.b s = T.b s := T.moved_fixed h.rho_ne (fun he => hmU (he ▸ h.rho))
    have hsa : S.col.Missing s (S.a p) := by
      rw [hpa]
      exact (AuditReceiver.kempe_missing_fixed_iff T.col z m (T.a p) p s haz
        (fun he => hmU (he ▸ haU))).2 (h.miss _ haU haz)
    have hpM : S.col.Missing p m :=
      (T.col.missing_kempeSwap z m m p p SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_right]; exact hpz)
    exact S.private_terminal hc ex ey hind ep hps hp hsa
      (by rw [hpa,hsb]; exact har) hmu hpM
  have hqm : ¬ T.col.Missing q m := by
    intro hh
    have hqM : T.col.Missing q z := hqz ▸ T.a_missing q eq hqs
    exact hpq (isolated_of_two_missing T.col hqM hh hl.symm)
  exact ⟨hpm,hqm,hl⟩

/-- Two flexible private L-rows cannot coexist, since after a
single common preparation they would be two additional endpoints
of the same locked path. -/
theorem two_private_L_impossible (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z : Fin 7} (h : T.OneSlot z)
    {p r : W} (ep : G.Adj x p) (hps : p ≠ s) (hp : ¬ G.Adj y p)
    (er : G.Adj x r) (hrs : r ≠ s) (hr : ¬ G.Adj y r)
    (hpr : p ≠ r) (hpz : T.a p ≠ z) (hrz : T.a r ≠ z)
    (hpM : T.col.Missing p z) (hrM : T.col.Missing r z) : False := by
  classical
  have haU := T.a_mem_U ep hps
  have hbU := T.a_mem_U er hrs
  have hsub : ({z,T.a p,T.a r}:Finset (Fin 7)) ⊆ T.U := by
    intro c hc'
    simp only [mem_insert,mem_singleton] at hc'
    rcases hc' with rfl | rfl | rfl
    · exact h.zmem
    · exact haU
    · exact hbU
  have hcard : ({z,T.a p,T.a r}:Finset (Fin 7)).card < T.U.card := by
    rw [h.leftCard]
    have h' : ({T.a p,T.a r}:Finset (Fin 7)).card ≤ 2 := by
      have h' := card_insert_le (T.a p) ({T.a r}:Finset (Fin 7))
      simpa using h'
    have h'':= card_insert_le z ({T.a p,T.a r}:Finset (Fin 7))
    omega
  obtain ⟨d,hdU,hd⟩ := exists_mem_notMem_of_card_lt_card hcard
  have hdz : d ≠ z := fun he => hd (by simp [he])
  have hdp : d ≠ T.a p := fun he => hd (by simp [he])
  have hdr : d ≠ T.a r := fun he => hd (by simp [he])
  obtain ⟨R,hst,hR,hRrho,_⟩ := T.set_rho hc ex ey hind h hdU hdz
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < R.M.card by rw [R.M_card hR]; decide)
  obtain ⟨S,hs,hS,hmV⟩ := R.free_active hc ex ey hind hR (mem_union_right _ hm)
  have hstable := hst.trans hs.1
  have hSp := hstable.1 p ep hps
  have hSr := hstable.1 r er hrs
  have hpa : S.a p ∈ S.N z := S.mem_N.mpr ⟨S.a_mem_U ep hps,hSp ▸ hpz,
    by rw [hSp,hs.2.1,hRrho]; exact hdp.symm⟩
  have hra : S.a r ∈ S.N z := S.mem_N.mpr ⟨S.a_mem_U er hrs,hSr ▸ hrz,
    by rw [hSr,hs.2.1,hRrho]; exact hdr.symm⟩
  have hmS : m ∈ S.M := by rw [hs.M_eq]; exact hm
  obtain ⟨q,eq,hqs,hqz⟩ := S.U_row hS.zmem
  have hpq : p ≠ q := fun he => (S.mem_N.mp hpa).2.1 ((congrArg S.a he).trans hqz)
  have hrq : r ≠ q := fun he => (S.mem_N.mp hra).2.1 ((congrArg S.a he).trans hqz)
  have hp' := (hstable.2.2 p).2 hpM
  have hr' := (hstable.2.2 r).2 hrM
  obtain ⟨hpm,hqm,hpl⟩ := S.private_z_path hc ex ey hind hS ep hps hp hpa hp' eq hqs hqz hmS hmV
  obtain ⟨hrm,_,hrl⟩ := S.private_z_path hc ex ey hind hS er hrs hr hra hr' eq hqs hqz hmS hmV
  have hqM : S.col.Missing q z := hqz ▸ S.a_missing q eq hqs
  exact S.col.three_kempe_ends_separate hpq.symm hrq.symm hpr
    (endpoint_of_missing_present S.col hqM hqm)
    (endpoint_of_missing_present S.col hp' hpm)
    (endpoint_of_missing_present S.col hr' hrm) hpl.symm hrl.symm

end DoubleStarTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.DoubleStarTable.private_z_path
#print axioms Main7A2.AuditSpecial.DoubleStarTable.two_private_L_impossible
