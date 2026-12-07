import Main7A2.TightLongPathBase
import Main7A2.TightThirdSwap
open Main7 Finset
namespace Main7A2.TightPalette.LongPath
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {k : ℕ} {x y : V}
variable (L : LongPath G x y) {A : Finset (Fin k)}

theorem separate_ends (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    (ht : G.degree L.t + 3 ≤ k) (hy : G.degree y < k) :
    ∃ B : Finset (Fin k), ∃ U : Table G x y k B, L.c U ≠ L.l U := by
  classical
  by_cases he : L.c T = L.l T
  · obtain ⟨B,U,b,hb,hbc,hbm,hm,hc,hmid,hl,_,_⟩ := L.spare_B_missing T hG ht hy
    have he' : L.c U = L.l U := hc.trans (he.trans hl.symm)
    have hp : ¬ U.col.Missing L.t (L.c U) := he'.symm ▸ L.l_present U
    obtain ⟨W,_,_,_,hs,hs',_,_⟩ := third_swap_exact U hG L.root.ne L.tx L.ty
      (L.c_mem U) hb (.inr ⟨hp,hm⟩)
    refine ⟨B,W,?_⟩
    have h1 : L.c W = L.c U := hs _ L.first
    have h2 : L.l W = b := by
      unfold l
      rw [hs',show U.col.colour L.last = L.c U from he'.symm,Equiv.swap_apply_left]
    rw [h1,h2,hc]
    exact hbc.symm
  · exact ⟨A,T,he⟩

/-- Make the first colour missing, keeping all three path colours and
any pre-existing missing middle colour. -/
theorem first_missing (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    (ht : G.degree L.t + 3 ≤ k) (hy : G.degree y < k)
    (hne : L.c T ≠ L.l T) :
    ∃ B : Finset (Fin k), ∃ U : Table G x y k B,
      L.c U = L.c T ∧ L.m U = L.m T ∧ L.l U = L.l T ∧
      U.col.Missing L.t (L.c U) ∧
      (T.col.Missing L.t (L.m T) → U.col.Missing L.t (L.m U)) ∧
      (L.m U ∈ B ↔ L.m T ∈ A) := by
  classical
  by_cases h : T.col.Missing L.t (L.c T)
  · exact ⟨A,T,rfl,rfl,rfl,h,id,Iff.rfl⟩
  · obtain ⟨B,U,b,hb,hbc,hbm,hm,hc,hmid,hl,hm0,hmem⟩ := L.spare_B_missing T hG ht hy
    have hp : ¬ U.col.Missing L.t (L.c U) := by rw [hc]; exact fun hh => h ((hm0 _).1 hh)
    obtain ⟨W,_,_,hm',hstar,hstar',hother,_⟩ := third_swap_exact U hG L.root.ne L.tx L.ty
      (L.c_mem U) hb (.inr ⟨hp,hm⟩)
    have hc' : L.c W = L.c U := hstar _ L.first
    have hmid' : L.m W = L.m U := hother _ _ L.middle (L.c_ne_m U).symm (by change L.m U ≠ b; rw [hmid]; exact hbm.symm)
    have hl' : L.l W = L.l U := hother _ _ L.last
      (by change L.l U ≠ L.c U; rw [hl,hc]; exact hne.symm)
      (by change L.l U ≠ b; intro he; exact L.l_present U (he.symm ▸ hm))
    refine ⟨B,W,hc'.trans hc,hmid'.trans hmid,hl'.trans hl,?_,?_,?_⟩
    · rw [hc',hm',Equiv.swap_apply_left]
      exact hm
    · intro hh
      rw [hmid',hm',Equiv.swap_apply_of_ne_of_ne (L.c_ne_m U).symm (by rw [hmid]; exact hbm.symm)]
      exact (hm0 _).2 (hmid.symm ▸ hh)
    · rw [hmid',hmid]
      exact hmem

/-- If the middle colour belongs to the second root palette, the
first and middle colours can simultaneously be made missing. -/
theorem both_missing_of_middle_B (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    (ht : G.degree L.t + 3 ≤ k) (hy : G.degree y < k)
    (hne : L.c T ≠ L.l T) (hc : T.col.Missing L.t (L.c T))
    (hB : L.m T ∉ A) :
    ∃ B : Finset (Fin k), ∃ U : Table G x y k B,
      L.c U = L.c T ∧ L.m U = L.m T ∧ L.l U = L.l T ∧
      U.col.Missing L.t (L.c U) ∧ U.col.Missing L.t (L.m U) ∧ L.m U ∉ B := by
  classical
  by_cases hm : T.col.Missing L.t (L.m T)
  · exact ⟨A,T,rfl,rfl,rfl,hc,hm,hB⟩
  · obtain ⟨W,_,haway,hm',hstar,_,hother,hfar⟩ := third_swap_exact T hG L.root.ne L.tx L.ty
      (L.c_mem T) hB (.inl ⟨hc,hm⟩)
    have e : (T.col.twoColour (L.c T) (L.m T)).Adj y L.r := ⟨L.first,Or.inl rfl⟩
    have hfar' : ¬ (T.col.twoColour (L.c T) (L.m T)).Reachable L.t L.r :=
      fun h => haway (h.trans e.reachable.symm)
    have h1 : L.c W = L.c T := hstar _ L.first
    have h2 : L.m W = L.m T := hfar _ _ L.middle hfar'
    have h3 : L.l W = L.l T := hother _ _ L.last hne.symm (L.m_ne_l T).symm
    have hmW : W.col.Missing L.t (L.m W) := by rw [h2,hm',Equiv.swap_apply_right]; exact hc
    obtain ⟨B,U,e1,e2,e3,hu,hmU,hmem⟩ := L.first_missing W hG ht hy
      (by rw [h1,h3]; exact hne)
    refine ⟨B,U,e1.trans h1,e2.trans h2,e3.trans h3,hu,hmU hmW,?_⟩
    exact fun h => hB (h2 ▸ (hmem.mp h))

end Main7A2.TightPalette.LongPath
