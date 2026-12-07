import Main7A2.TightLongBothMissing
open Main7 Finset
namespace Main7A2.TightPalette.LongPath
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {k : ℕ} {x y : V}
variable (L : LongPath G x y) {A : Finset (Fin k)}

theorem middle_last_in_B (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    (ht : G.degree L.t + 3 ≤ k) (hy : G.degree y < k)
    (hne : L.c T ≠ L.l T)
    (hc : T.col.Missing L.t (L.c T)) (hm : T.col.Missing L.t (L.m T)) :
    ∃ B : Finset (Fin k), ∃ U : Table G x y k B,
      L.c U ≠ L.l U ∧ U.col.Missing L.t (L.c U) ∧ U.col.Missing L.t (L.m U) ∧
      L.m U ∉ B ∧ L.l U ∉ B := by
  classical
  obtain ⟨B,U,hc',hm',hl',hlB,hmiss,_⟩ := L.last_in_B T hG ht hy hne
  have hcU : U.col.Missing L.t (L.c U) := by rw [hc']; exact (hmiss _).2 hc
  have hmU : U.col.Missing L.t (L.m U) := by rw [hm']; exact (hmiss _).2 hm
  have hneU : L.c U ≠ L.l U := by rw [hc',hl']; exact hne
  by_cases hMA : L.m U ∈ B
  · obtain ⟨C,W,hC,hmissW,hstar,hother,hkeep⟩ := root_swap_away U hG L.root.ne L.tx L.ty
        hMA hlB (.inl ⟨hmU,L.l_present U⟩)
    have e : (U.col.twoColour (L.m U) (L.l U)).Adj L.t L.s := ⟨L.last,Or.inr rfl⟩
    have f : (U.col.twoColour (L.m U) (L.l U)).Adj L.r L.s := ⟨L.middle,Or.inl rfl⟩
    have hcW : L.c W = L.c U := hother _ _ L.first (L.c_ne_m U) hneU
    have hmW : L.m W = L.m U := hkeep _ _ L.middle (e.reachable.trans f.reachable.symm)
    have hlW : L.l W = L.l U := hstar _ L.last
    have hmB : L.m W ∉ C := by rw [hmW,hC,Equiv.swap_apply_left]; exact hlB
    obtain ⟨D,Z,h1,h2,h3,hlD,hmissZ,hmem⟩ := L.last_in_B W hG ht hy
      (by rw [hcW,hlW]; exact hneU)
    refine ⟨D,Z,?_,?_,?_,fun h => hmB (hmem.mp h),hlD⟩
    · rw [h1,h3,hcW,hlW]; exact hneU
    · rw [h1,hcW]; exact (hmissZ _).2 ((hmissW _).2 hcU)
    · rw [h2,hmW]; exact (hmissZ _).2 ((hmissW _).2 hmU)
  · exact ⟨B,U,hneU,hcU,hmU,hMA,hlB⟩

theorem normalized_impossible (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    (hne : L.c T ≠ L.l T)
    (hc : T.col.Missing L.t (L.c T)) (hm : T.col.Missing L.t (L.m T))
    (hmB : L.m T ∉ A) (hlB : L.l T ∉ A) : False := by
  obtain ⟨W,_,_,hmiss,hstar,hstar',hother,_⟩ := third_swap_exact T hG L.root.ne L.tx L.ty
    (L.c_mem T) hlB (.inl ⟨hc,L.l_present T⟩)
  have hcW : L.c W = L.c T := hstar _ L.first
  have hmW : L.m W = L.m T := hother _ _ L.middle (L.c_ne_m T).symm (L.m_ne_l T)
  have hlW : L.l W = L.c T := by
    unfold l
    rw [hstar',show T.col.colour L.last = L.l T from rfl,Equiv.swap_apply_right]
  have hmissM : W.col.Missing L.t (L.m T) := by
    rw [hmiss,Equiv.swap_apply_of_ne_of_ne (L.c_ne_m T).symm (L.m_ne_l T)]
    exact hm
  have hpresC : ¬ W.col.Missing L.t (L.c T) := fun h => h L.last hlW
  -- Three degree-one endpoints in the same alternating component.
  let a := L.c T
  let b := L.m T
  have hA : a ∈ A := L.c_mem T
  have hB : b ∉ A := hmB
  have hX : ∃! w, (W.col.twoColour a b).Adj x w := by
    obtain ⟨w,e,he⟩ := W.col.exists_colour_of_not_missing (show ¬ W.col.Missing x b from
      fun h => hB ((W.missX b).1 h))
    refine ⟨w,⟨e,Or.inr he⟩,?_⟩
    rintro u ⟨f,hf | hf⟩
    · exact (((W.missX a).2 hA) f hf).elim
    · by_contra hn
      exact W.col.proper f e hn (hf.trans he.symm)
  have hY : ∃! w, (W.col.twoColour a b).Adj y w := by
    refine ⟨L.r,⟨L.first,Or.inl hcW⟩,?_⟩
    rintro u ⟨f,hf | hf⟩
    · by_contra hn
      exact W.col.proper f L.first hn (hf.trans hcW.symm)
    · exact (((W.missY b).2 hB) f hf).elim
  have hT : ∃! w, (W.col.twoColour a b).Adj L.t w := by
    refine ⟨L.s,⟨L.last,Or.inl hlW⟩,?_⟩
    rintro u ⟨f,hf | hf⟩
    · by_contra hn
      exact W.col.proper f L.last hn (hf.trans hlW.symm)
    · exact (hmissM f hf).elim
  have hlink := root_link W hG hA hB
  have hsep := W.col.three_kempe_ends_separate L.root.ne L.tx.symm L.ty.symm hX hY hT hlink
  have e : (W.col.twoColour a b).Adj y L.r := ⟨L.first,Or.inl hcW⟩
  have f : (W.col.twoColour a b).Adj L.r L.s := ⟨L.middle,Or.inr hmW⟩
  have g : (W.col.twoColour a b).Adj L.t L.s := ⟨L.last,Or.inl hlW⟩
  exact hsep (hlink.trans (e.reachable.trans (f.reachable.trans g.reachable.symm)))

theorem degree_bound (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    (hy : G.degree y < k) : k ≤ G.degree L.t + 2 := by
  by_contra h
  have ht : G.degree L.t + 3 ≤ k := by omega
  obtain ⟨B,U,hne⟩ := L.separate_ends T hG ht hy
  obtain ⟨C,W,h1,_,h3,hc,_,_⟩ := L.first_missing U hG ht hy hne
  have hn : L.c W ≠ L.l W := by rw [h1,h3]; exact hne
  obtain ⟨D,Z,j1,_,j3,hcZ,hmZ⟩ := L.both_missing W hG ht hy hn hc
  have hnZ : L.c Z ≠ L.l Z := by rw [j1,j3]; exact hn
  obtain ⟨E,Q,hh,hq,hmq,hmB,hlB⟩ := L.middle_last_in_B Z hG ht hy hnZ hcZ hmZ
  exact L.normalized_impossible Q hG hh hq hmq hmB hlB

end Main7A2.TightPalette.LongPath
