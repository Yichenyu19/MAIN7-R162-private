import Main7A2.TightLongNormalize
open Main7 Finset
namespace Main7A2.TightPalette.LongPath
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {k : ℕ} {x y : V}
variable (L : LongPath G x y) {A : Finset (Fin k)}

theorem both_missing (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    (ht : G.degree L.t + 3 ≤ k) (hy : G.degree y < k)
    (hne : L.c T ≠ L.l T) (hc : T.col.Missing L.t (L.c T)) :
    ∃ B : Finset (Fin k), ∃ U : Table G x y k B,
      L.c U = L.c T ∧ L.m U = L.m T ∧ L.l U = L.l T ∧
      U.col.Missing L.t (L.c U) ∧ U.col.Missing L.t (L.m U) := by
  classical
  by_cases hm : T.col.Missing L.t (L.m T)
  · exact ⟨A,T,rfl,rfl,rfl,hc,hm⟩
  by_cases hb0 : L.m T ∈ A
  · obtain ⟨B,U,b,hb,hbc,hbm,hmb,hc',hm',hl',hmiss,hmem⟩ := L.spare_B_missing T hG ht hy
    have hMA : L.m U ∈ B := hm' ▸ hmem.mpr hb0
    have hMU : ¬ U.col.Missing L.t (L.m U) := by rw [hm']; exact fun h => hm ((hmiss _).1 h)
    have hCU : U.col.Missing L.t (L.c U) := by rw [hc']; exact (hmiss _).2 hc
    have hcb : L.c U ≠ b := by rw [hc']; exact hbc.symm
    have hlb : L.l U ≠ b := fun h => L.l_present U (h.symm ▸ hmb)
    have hne' : L.c U ≠ L.l U := by rw [hc',hl']; exact hne
    by_cases hr : (U.col.twoColour (L.m U) b).Reachable L.t L.r
    · obtain ⟨C,W,hC,hmissW,_,hother,hkeep⟩ := root_swap_away U hG L.root.ne L.tx L.ty
        hMA hb (.inr ⟨hMU,hmb⟩)
      have hcW : L.c W = L.c U := hother _ _ L.first (L.c_ne_m U) hcb
      have hmW : L.m W = L.m U := hkeep _ _ L.middle hr
      have hlW : L.l W = L.l U := hother _ _ L.last (L.m_ne_l U).symm hlb
      have hMB : L.m W ∉ C := by
        rw [hmW,hC,Equiv.swap_apply_left]
        exact hb
      have hcW' : W.col.Missing L.t (L.c W) := by rw [hcW]; exact (hmissW _).2 hCU
      obtain ⟨D,Z,e1,e2,e3,h1,h2,_⟩ := L.both_missing_of_middle_B W hG ht hy
        (by rw [hcW,hlW]; exact hne') hcW' hMB
      exact ⟨D,Z,e1.trans (hcW.trans hc'),e2.trans (hmW.trans hm'),e3.trans (hlW.trans hl'),h1,h2⟩
    · obtain ⟨W,_,_,hmissW,hstar,_,hother,hfar⟩ := third_swap_exact U hG L.root.ne L.tx L.ty
        hMA hb (.inr ⟨hMU,hmb⟩)
      have hcW : L.c W = L.c U := hstar _ L.first
      have hmW : L.m W = L.m U := hfar _ _ L.middle hr
      have hlW : L.l W = L.l U := hother _ _ L.last (L.m_ne_l U).symm hlb
      refine ⟨B,W,hcW.trans hc',hmW.trans hm',hlW.trans hl',?_,?_⟩
      · rw [hcW,hmissW,Equiv.swap_apply_of_ne_of_ne (L.c_ne_m U) hcb]
        exact hCU
      · rw [hmW,hmissW,Equiv.swap_apply_left]
        exact hmb
  · obtain ⟨B,U,h1,h2,h3,h4,h5,_⟩ := L.both_missing_of_middle_B T hG ht hy hne hc hb0
    exact ⟨B,U,h1,h2,h3,h4,h5⟩

/-- Move the last colour into the second root palette while keeping
the physical path and the remote missing palette unchanged. -/
theorem last_in_B (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    (ht : G.degree L.t + 3 ≤ k) (hy : G.degree y < k)
    (hne : L.c T ≠ L.l T) :
    ∃ B : Finset (Fin k), ∃ U : Table G x y k B,
      L.c U = L.c T ∧ L.m U = L.m T ∧ L.l U = L.l T ∧ L.l U ∉ B ∧
      (∀ q, U.col.Missing L.t q ↔ T.col.Missing L.t q) ∧
      (L.m U ∈ B ↔ L.m T ∈ A) := by
  classical
  obtain ⟨B,U,b,hb,hbc,hbm,hm,hc,hm',hl,hmiss,hmem⟩ := L.spare_B_missing T hG ht hy
  by_cases hA : L.l U ∈ B
  · obtain ⟨C,W,hC,hmissW,hstar,hother,_⟩ := root_swap_away U hG L.root.ne L.tx L.ty
        hA hb (.inr ⟨L.l_present U,hm⟩)
    have hcW : L.c W = L.c U := hother _ _ L.first (by change L.c U ≠ L.l U; rw [hc,hl]; exact hne)
      (by change L.c U ≠ b; rw [hc]; exact hbc.symm)
    have hmW : L.m W = L.m U := hother _ _ L.middle (L.m_ne_l U) (by change L.m U ≠ b; rw [hm']; exact hbm.symm)
    have hlW : L.l W = L.l U := hstar _ L.last
    refine ⟨C,W,hcW.trans hc,hmW.trans hm',hlW.trans hl,?_,fun q => (hmissW q).trans (hmiss q),?_⟩
    · rw [hlW,hC,Equiv.swap_apply_left]
      exact hb
    · rw [hmW,hC,Equiv.swap_apply_of_ne_of_ne (L.m_ne_l U)
        (show L.m U ≠ b by rw [hm']; exact hbm.symm),hm']
      exact hmem
  · exact ⟨B,U,hc,hm',hl,hA,hmiss,by rw [hm']; exact hmem⟩

end Main7A2.TightPalette.LongPath
