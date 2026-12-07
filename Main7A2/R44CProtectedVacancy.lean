import Main7A2.R43COrdinaryCounting
import Main7A2.TightThirdSwap
open Main7 Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2.TightPalette.LongPath
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {k : ℕ} {x y : V}
variable (L : LongPath G x y) {A : Finset (Fin k)}

/-- A protected exterior vacancy exchange, with the two colour
positions in either order. -/
theorem r44c_cross_swap (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    {a b : Fin k} (hab : a ∈ A ↔ b ∉ A)
    (ha : T.col.Missing L.t a) (hb : ¬ T.col.Missing L.t b) :
    ∃ U : Table G x y k A,
      (∀ c, U.col.Missing L.t c ↔ T.col.Missing L.t (Equiv.swap a b c)) ∧
      (∀ v (e : (FanRoot G x y).Adj y v), U.col.colour e = T.col.colour e) ∧
      (∀ v (e : (FanRoot G x y).Adj L.t v),
        U.col.colour e = Equiv.swap a b (T.col.colour e)) ∧
      (∀ u v (e : (FanRoot G x y).Adj u v),
        T.col.colour e ≠ a → T.col.colour e ≠ b → U.col.colour e = T.col.colour e) := by
  classical
  by_cases hA : a ∈ A
  · obtain ⟨U,_,_,hm,hy,ht,ho,_⟩ :=
      third_swap_exact T hG L.root.ne L.tx L.ty hA (hab.mp hA) (.inl ⟨ha,hb⟩)
    exact ⟨U,hm,hy,ht,ho⟩
  · have hB : b ∈ A := by by_contra h; exact hA (hab.mpr h)
    obtain ⟨U,_,_,hm,hy,ht,ho,_⟩ :=
      third_swap_exact T hG L.root.ne L.tx L.ty hB hA (.inr ⟨hb,ha⟩)
    refine ⟨U,?_,hy,?_,fun u v e ha' hb' => ho u v e hb' ha'⟩
    · intro c
      simpa only [Equiv.swap_comm b a] using hm c
    · intro v e
      simpa only [Equiv.swap_comm b a] using ht v e

theorem r44c_other_vacancy (T : Table G x y k A)
    (ht : G.degree L.t + 2 ≤ k) (q : Fin k) :
    ∃ p, T.col.Missing L.t p ∧ p ≠ q := by
  classical
  let M := T.col.retainedMissing univ L.t
  have hn := T.col.degree_add_fanMissing L.root L.t
  simp only [L.tx,L.ty,or_self,ite_false,Nat.add_zero] at hn
  change G.degree L.t + M.card = k at hn
  obtain ⟨p,hp,hnp⟩ := exists_mem_notMem_of_card_lt_card
    (show ({q}:Finset (Fin k)).card < M.card by simp; omega)
  exact ⟨p,(mem_filter.mp hp).2,fun h => hnp (by simp [h])⟩

theorem r44c_opposite_spare (hA : 3 ≤ A.card)
    (hB : 3 ≤ (univ \ A).card) (a q r : Fin k) :
    ∃ b : Fin k, (b ∈ A ↔ a ∉ A) ∧ b ≠ q ∧ b ≠ r := by
  classical
  have hqr : ({q,r}:Finset (Fin k)).card ≤ 2 := by
    have h := card_insert_le q ({r}:Finset (Fin k))
    simpa using h
  by_cases ha : a ∈ A
  · obtain ⟨b,hb,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({q,r}:Finset (Fin k)).card < (univ \ A).card by omega)
    exact ⟨b,by simp [ha,(mem_sdiff.mp hb).2],fun h => hn (by simp [h]),fun h => hn (by simp [h])⟩
  · obtain ⟨b,hb,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({q,r}:Finset (Fin k)).card < A.card by omega)
    exact ⟨b,by simp [ha,hb],fun h => hn (by simp [h]),fun h => hn (by simp [h])⟩

/-- Move a vacancy to a target colour while avoiding two protected
positions q and the selected last edge. Two exterior swaps suffice. -/
theorem r44c_vacancy_avoid (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    (hA : 3 ≤ A.card) (hB : 3 ≤ (univ \ A).card)
    (ht : G.degree L.t + 2 ≤ k)
    {q d : Fin k} (hq : T.col.Missing L.t q) (hdq : d ≠ q) (hdl : d ≠ L.l T) :
    ∃ U : Table G x y k A, U.col.Missing L.t d ∧ U.col.Missing L.t q ∧
      L.c U = L.c T ∧ L.l U = L.l T ∧
      (T.col.colour L.middle = q → U.col.colour L.middle = q) := by
  classical
  by_cases hd : T.col.Missing L.t d
  · exact ⟨T,hd,hq,rfl,rfl,id⟩
  obtain ⟨p,hp,hpq⟩ := L.r44c_other_vacancy T ht q
  have hpl : p ≠ L.l T := fun h => L.l_present T (h ▸ hp)
  have hpd : p ≠ d := fun h => hd (h ▸ hp)
  have step (U : Table G x y k A) {a b : Fin k}
      (hab : a ∈ A ↔ b ∉ A) (ha : U.col.Missing L.t a)
      (hb : ¬ U.col.Missing L.t b) (haq : a ≠ q) (hbq : b ≠ q)
      (hal : a ≠ L.l U) (hbl : b ≠ L.l U) :
      ∃ W : Table G x y k A, W.col.Missing L.t b ∧
        (W.col.Missing L.t q ↔ U.col.Missing L.t q) ∧
        L.c W = L.c U ∧ L.l W = L.l U ∧
        (U.col.colour L.middle = q → W.col.colour L.middle = q) := by
    obtain ⟨W,hm,hy,hs,ho⟩ := L.r44c_cross_swap U hG hab ha hb
    refine ⟨W,(hm b).2 (by rw [Equiv.swap_apply_right]; exact ha),?_,hy _ L.first,?_,?_⟩
    · rw [hm,Equiv.swap_apply_of_ne_of_ne haq.symm hbq.symm]
    · change W.col.colour L.last = L.l U
      rw [hs]
      exact Equiv.swap_apply_of_ne_of_ne hal.symm hbl.symm
    · intro h
      rw [ho _ _ L.middle (by rw [h]; exact haq.symm) (by rw [h]; exact hbq.symm),h]
  by_cases hcross : p ∈ A ↔ d ∉ A
  · obtain ⟨U,hu,hq',hc,hl,hm⟩ := step T hcross hp hd hpq hdq hpl hdl
    exact ⟨U,hu,hq'.2 hq,hc,hl,hm⟩
  obtain ⟨b,hb,hbq,hbl⟩ := r44c_opposite_spare hA hB p q (L.l T)
  have hpd' : p ∈ A ↔ d ∈ A := by tauto
  have hpb : p ∈ A ↔ b ∉ A := by tauto
  have hbd : b ∈ A ↔ d ∉ A := by tauto
  by_cases hbm : T.col.Missing L.t b
  · obtain ⟨U,hu,hq',hc,hl,hm⟩ := step T hbd hbm hd hbq hdq hbl hdl
    exact ⟨U,hu,hq'.2 hq,hc,hl,hm⟩
  obtain ⟨U,hu,hq',hc,hl,hm⟩ := step T hpb hp hbm hpq hbq hpl hbl
  have hdb : d ≠ b := by intro h; rw [h] at hbd; tauto
  -- The first swap avoids the target d. Derive its continued presence
  -- directly from the swap, rather than from a separate colour-table premise.
  obtain ⟨U',hm',hy',hs',ho'⟩ := L.r44c_cross_swap T hG hpb hp hbm
  have hd' : ¬ U'.col.Missing L.t d := by
    rw [hm',Equiv.swap_apply_of_ne_of_ne hpd.symm hdb]
    exact hd
  have hb' : U'.col.Missing L.t b := (hm' b).2 (by rw [Equiv.swap_apply_right]; exact hp)
  have hq'' : U'.col.Missing L.t q := (hm' q).2 (by rw [Equiv.swap_apply_of_ne_of_ne hpq.symm hbq.symm]; exact hq)
  have hl' : L.l U' = L.l T := by
    change U'.col.colour L.last = L.l T
    rw [hs']
    exact Equiv.swap_apply_of_ne_of_ne hpl.symm hbl.symm
  obtain ⟨W,hw,hqw,hcw,hlw,hmw⟩ := step U' hbd hb' hd' hbq hdq
    (by rw [hl']; exact hbl) (by rw [hl']; exact hdl)
  refine ⟨W,hw,hqw.2 hq'',hcw.trans (hy' _ L.first),hlw.trans hl',?_⟩
  intro h
  apply hmw
  rw [ho' _ _ L.middle (by rw [h]; exact hpq.symm) (by rw [h]; exact hbq.symm),h]

end Main7A2.TightPalette.LongPath
#print axioms Main7A2.TightPalette.LongPath.r44c_cross_swap
#print axioms Main7A2.TightPalette.LongPath.r44c_other_vacancy
#print axioms Main7A2.TightPalette.LongPath.r44c_opposite_spare
#print axioms Main7A2.TightPalette.LongPath.r44c_vacancy_avoid
