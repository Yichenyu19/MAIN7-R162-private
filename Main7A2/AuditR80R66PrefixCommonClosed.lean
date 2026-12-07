import Main7A2.AuditR80R66PrefixPreparation
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {G : SimpleGraph W} [DecidableRel G.Adj]
namespace DoubleStarTable
variable {x y s : W} (T : DoubleStarTable G x y s)

/-- Restore via a prepared prefix when the terminal Q_z is common.
If its head lies in N, use the prepared vacant M-position. -/
theorem prefix_common_impossible (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z m : Fin 7} (h : T.OneSlot z)
    {p q : W} (ep : G.Adj x p) (hps : p ≠ s)
    (eq : G.Adj x q) (hqs : q ≠ s) (eyq : G.Adj y q)
    (hpq : p ≠ q) (hqz : T.a q = z)
    (hp : T.ReadyPrefix p z) (hm : m ∈ T.M) (hmV : m ∉ T.Vpal) : False := by
  classical
  obtain ⟨hpa,hpz,hpref⟩ := hp
  obtain ⟨haU,haz,har⟩ := T.mem_N.mp hpa
  have hheadZ : T.b q ≠ z := fun he => T.compatible q eq eyq hqs (hqz.trans he.symm)
  have hheadR : T.b q ≠ T.b s := T.b_inj q s eyq ey hqs
  by_cases hheadU : T.b q ∈ T.U
  · let n := T.b q
    have hn : n ∈ T.N z := T.mem_N.mpr ⟨hheadU,hheadZ,hheadR⟩
    obtain ⟨S,hr,hS,hqm,hkeep,hpal⟩ := T.slide_to hc ex ey hind h hn hm
      (i := n) (j := m) (.inl ⟨rfl,rfl⟩) eyq rfl hmV
    have ha := hr.1.1 p ep hps
    have hq := hr.1.1 q eq hqs
    have hnew : (G.Adj y p ∧ S.b p = z ∧ S.a p ∉ S.Vpal) ∨
        (¬ G.Adj y p ∧ z ∉ S.Vpal) := by
      rcases hpref with h' | h'
      · refine .inl ⟨h'.1,(hkeep p h'.1 hpq).trans h'.2.1,?_⟩
        rw [ha,hpal]
        have hne : T.a p ≠ m := fun he => (T.mem_M.mp hm) (he ▸ haU)
        simp only [mem_insert,mem_erase,not_or]
        exact ⟨hne,fun he => h'.2.2 he.2⟩
      · refine .inr ⟨h'.1,?_⟩
        rw [hpal]
        simp only [mem_insert,mem_erase,not_or]
        exact ⟨fun he => (T.mem_M.mp hm) (he ▸ h.zmem),fun he => h'.2 he.2⟩
    exact S.prefix_terminal hc ex ey hind ep hps eq hqs hpq (hq.trans hqz)
      ((hr.1.2.2 p).2 hpz) (hqm ▸ S.b_missing q eyq)
      (by rw [hr.1.U_eq]; exact T.mem_M.mp hm)
      (by rw [ha]; exact (hr.1.2.1 _).2 (h.miss _ haU haz))
      (by rw [ha,hr.2.1]; exact har) hnew (fun _ => hqm)
  · exact T.prefix_terminal hc ex ey hind ep hps eq hqs hpq hqz hpz
      (T.b_missing q eyq) hheadU (h.miss _ haU haz) har hpref (fun _ => rfl)

/-- A counted L-row and a common Q_z cannot coexist. -/
theorem counted_L_common_Z_impossible (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z : Fin 7} (h : T.OneSlot z)
    {p q : W} (ep : G.Adj x p) (hps : p ≠ s)
    (eq : G.Adj x q) (hqs : q ≠ s) (eyq : G.Adj y q)
    (hpq : p ≠ q) (haz : T.a p ≠ z) (hqz : T.a q = z) (hp : T.Counted p) : False := by
  obtain ⟨S,hS,hfix,hready,m,hm,hmV⟩ := T.prepare_prefix hc ex ey hind h ep hps haz hp
  exact S.prefix_common_impossible hc ex ey hind hS ep hps eq hqs eyq hpq
    ((hfix q eq hqs).trans hqz) hready hm hmV

end DoubleStarTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.DoubleStarTable.prefix_common_impossible
#print axioms Main7A2.AuditSpecial.DoubleStarTable.counted_L_common_Z_impossible
