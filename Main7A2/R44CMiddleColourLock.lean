import Main7A2.R44CProtectedVacancy
open Main7 Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2.TightPalette.LongPath
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {k : ℕ} {x y : V}
variable (L : LongPath G x y) {A : Finset (Fin k)}

/-- Move the selected last edge to any opposite colour while
keeping one missing colour frozen, including every edge of it. -/
theorem r44c_last_opposite (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    (hA : 3 ≤ A.card) (hB : 3 ≤ (univ \ A).card)
    (ht : G.degree L.t + 2 ≤ k)
    {q d : Fin k} (hq : T.col.Missing L.t q) (hdq : d ≠ q)
    (hd : d ∈ A ↔ L.l T ∉ A) :
    ∃ U : Table G x y k A, U.col.Missing L.t q ∧ L.c U = L.c T ∧
      L.l U = d ∧ (L.m T = q → L.m U = q) := by
  classical
  have hdl : d ≠ L.l T := by intro h; rw [h] at hd; tauto
  have hql : q ≠ L.l T := fun h => L.l_present T (h ▸ hq)
  obtain ⟨W,hw,hqw,hcw,hlw,hmw⟩ := L.r44c_vacancy_avoid T hG hA hB ht hq hdq hdl
  have hd' : d ∈ A ↔ L.l W ∉ A := by rw [hlw]; exact hd
  obtain ⟨U,hm,hy,hs,ho⟩ := L.r44c_cross_swap W hG hd' hw (L.l_present W)
  refine ⟨U,?_,(hy _ L.first).trans hcw,?_,?_⟩
  · rw [hm,Equiv.swap_apply_of_ne_of_ne hdq.symm (show q ≠ L.l W by rw [hlw]; exact hql)]
    exact hqw
  · unfold l
    rw [hs,show W.col.colour L.last = L.l W from rfl,Equiv.swap_apply_right]
  · intro h
    have hh := hmw h
    change W.col.colour L.middle = q at hh
    change U.col.colour L.middle = q
    rw [ho _ _ L.middle (by rw [hh]; exact hdq.symm)
      (by rw [hh,hlw]; exact hql),hh]

theorem r44c_last_to (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    (hA : 3 ≤ A.card) (hB : 3 ≤ (univ \ A).card)
    (ht : G.degree L.t + 2 ≤ k)
    {q d : Fin k} (hq : T.col.Missing L.t q) (hdq : d ≠ q) :
    ∃ U : Table G x y k A, U.col.Missing L.t q ∧ L.c U = L.c T ∧
      L.l U = d ∧ (L.m T = q → L.m U = q) := by
  classical
  by_cases hd : d = L.l T
  · exact ⟨T,hq,rfl,hd.symm,id⟩
  by_cases hcross : d ∈ A ↔ L.l T ∉ A
  · exact L.r44c_last_opposite T hG hA hB ht hq hdq hcross
  obtain ⟨b,hb,hbq,_⟩ := r44c_opposite_spare hA hB (L.l T) q d
  obtain ⟨W,hqw,hcw,hlw,hmw⟩ := L.r44c_last_opposite T hG hA hB ht hq hbq hb
  have hh : d ∈ A ↔ L.l W ∉ A := by rw [hlw]; tauto
  obtain ⟨U,hqu,hcu,hlu,hmu⟩ := L.r44c_last_opposite W hG hA hB ht hqw hdq hh
  exact ⟨U,hqu,hcu.trans hcw,hlu,fun h => hmu (hmw h)⟩

/-- If the middle colour is in the opposite palette and is absent
at the end, moving the last edge to the first colour creates a
third endpoint on a locked root path. -/
theorem r44c_middle_B_present (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    (hA : 3 ≤ A.card) (hB : 3 ≤ (univ \ A).card)
    (ht : G.degree L.t + 2 ≤ k) (hmB : L.m T ∉ A) :
    ¬ T.col.Missing L.t (L.m T) := by
  classical
  intro hm
  obtain ⟨U,hu,hc,hl,hm'⟩ := L.r44c_last_to T hG hA hB ht hm (L.c_ne_m T)
  have hma : L.m U = L.m T := hm' rfl
  have he : L.c U = L.l U := hc.trans hl.symm
  have hmiss : U.col.Missing L.t (L.m U) := by rw [hma]; exact hu
  have hb : L.m U ∉ A := by rw [hma]; exact hmB
  have hlink := root_link U hG (L.c_mem U) hb
  have hx := NearOrbit.endpoint_of_missing_present U.col
    ((U.missX _).2 (L.c_mem U)) (fun h => hb ((U.missX _).1 h))
  have hy := NearOrbit.endpoint_of_present_missing U.col
    (fun h => h L.first rfl) ((U.missY _).2 hb)
  have hz := NearOrbit.endpoint_of_present_missing U.col
    (fun h => h L.last he.symm) hmiss
  have hsep := U.col.three_kempe_ends_separate L.root.ne L.tx.symm L.ty.symm hx hy hz hlink
  have e : (U.col.twoColour (L.c U) (L.m U)).Adj y L.r := ⟨L.first,.inl rfl⟩
  have f : (U.col.twoColour (L.c U) (L.m U)).Adj L.r L.s := ⟨L.middle,.inr rfl⟩
  have g : (U.col.twoColour (L.c U) (L.m U)).Adj L.t L.s := ⟨L.last,.inl he.symm⟩
  exact hsep (hlink.trans (e.reachable.trans (f.reachable.trans g.reachable.symm)))

/-- Middle colour universally present, regardless of palette. -/
theorem r44c_middle_present (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    (hA : 3 ≤ A.card) (hB : 3 ≤ (univ \ A).card)
    (ht : G.degree L.t + 2 ≤ k) : ¬ T.col.Missing L.t (L.m T) := by
  classical
  intro hm
  by_cases hM : L.m T ∈ A
  · obtain ⟨b,hb,hbm,_⟩ := r44c_opposite_spare hA hB (L.m T) (L.m T) (L.c T)
    have hbB : b ∉ A := by tauto
    obtain ⟨U,hmu,_,hlu,hmU⟩ := L.r44c_last_to T hG hA hB ht hm hbm
    have hme : L.m U = L.m T := hmU rfl
    have hmA : L.m U ∈ A := by rw [hme]; exact hM
    have hlB : L.l U ∉ A := by rw [hlu]; exact hbB
    have hmiss : U.col.Missing L.t (L.m U) := by rw [hme]; exact hmu
    obtain ⟨W,hW,_,hmW,_,_,_,_⟩ := third_swap_exact U hG L.root.ne L.tx L.ty
      hmA hlB (.inl ⟨hmiss,L.l_present U⟩)
    have el : (U.col.twoColour (L.m U) (L.l U)).Adj L.t L.s := ⟨L.last,.inr rfl⟩
    have eM : W.col.colour L.middle = L.l U := by
      rw [hW,U.col.kempeSwap_colour_of_reachable (L.m U) (L.l U) L.middle
        (el.reachable.trans (show (U.col.twoColour (L.m U) (L.l U)).Reachable L.s L.r from
          (show (U.col.twoColour (L.m U) (L.l U)).Adj L.r L.s from ⟨L.middle,.inl rfl⟩).reachable.symm)),
        show U.col.colour L.middle = L.m U from rfl,Equiv.swap_apply_left]
    have hmb : W.col.Missing L.t (L.l U) := (hmW _).2 (by rw [Equiv.swap_apply_right]; exact hmiss)
    apply L.r44c_middle_B_present W hG hA hB ht (by change W.col.colour L.middle ∉ A; rw [eM]; exact hlB)
    change W.col.Missing L.t (W.col.colour L.middle)
    rw [eM]
    exact hmb
  · exact L.r44c_middle_B_present T hG hA hB ht hM hm

end Main7A2.TightPalette.LongPath
#print axioms Main7A2.TightPalette.LongPath.r44c_last_to
#print axioms Main7A2.TightPalette.LongPath.r44c_middle_present
