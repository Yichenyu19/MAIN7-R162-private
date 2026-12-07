import Main7A2.AuditR78R66DoubleStarExchange
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
open NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace DoubleStarTable
variable {x y s : V} (T : DoubleStarTable G x y s)

theorem unassigned_present (hc : SevenCritical G)
    (ex : G.Adj x s) (ey : G.Adj y s) (hxy : ¬ G.Adj x y)
    {m : Fin 7} (hm : m ∉ T.U) (hr : m ≠ T.b s) :
    ¬ T.col.Missing s m :=
  fun h => hc.no_seven_colour (T.restore ex ey hxy m h hm hr)

theorem other_a_fixed {n m : Fin 7} {q v z : V}
    (eq : G.Adj x q) (hqs : q ≠ s) (hqn : T.a q = n)
    (ev : G.Adj x v) (hvs : v ≠ s) (hvq : v ≠ q) (hm : m ∉ T.U) :
    T.moved n m z T.a v = T.a v := by
  apply T.moved_fixed
  · exact fun h => T.a_inj v q ev eq hvs hqs hvq (h.trans hqn.symm)
  · exact fun h => hm (h ▸ T.a_mem_U ev hvs)

theorem exchanged_unused_of_not_reached {n m : Fin 7} {q z : V}
    (eq : G.Adj x q) (hqs : q ≠ s) (hqn : T.a q = n)
    (hm : m ∉ T.U) (hb : n ∉ T.Vpal ∨ m ∉ T.Vpal)
    (hq : ¬ (T.col.twoColour n m).Reachable z q) :
    m ∉ (T.exchanged n m z (.inr hm) hb).U := by
  classical
  intro h
  obtain ⟨v,ev,hvs,he⟩ := (T.exchanged n m z (.inr hm) hb).U_row h
  change T.moved n m z T.a v = m at he
  by_cases hv : v = q
  · subst v
    rw [moved,if_neg hq] at he
    exact hm (he ▸ T.a_mem_U eq hqs)
  · rw [T.other_a_fixed eq hqs hqn ev hvs hv hm] at he
    exact hm (he ▸ T.a_mem_U ev hvs)

theorem exchanged_unused_of_reached {n m : Fin 7} {q z : V}
    (eq : G.Adj x q) (hqs : q ≠ s) (hqn : T.a q = n)
    (hm : m ∉ T.U) (hb : n ∉ T.Vpal ∨ m ∉ T.Vpal)
    (hne : n ≠ m) (hq : (T.col.twoColour n m).Reachable z q) :
    n ∉ (T.exchanged n m z (.inr hm) hb).U := by
  classical
  intro h
  obtain ⟨v,ev,hvs,he⟩ := (T.exchanged n m z (.inr hm) hb).U_row h
  change T.moved n m z T.a v = n at he
  by_cases hv : v = q
  · subst v
    rw [moved,if_pos hq,hqn,Equiv.swap_apply_left] at he
    exact hne he.symm
  · rw [T.other_a_fixed eq hqs hqn ev hvs hv hm] at he
    exact T.a_inj v q ev eq hvs hqs hv (he.trans hqn.symm)

/-- A full physical exchange touching just one of the assigned
x-row Q_n and the common root s would allow restoration. Therefore
if it cannot touch both, it touches neither. -/
theorem exchange_avoids (hc : SevenCritical G)
    (ex : G.Adj x s) (ey : G.Adj y s) (hxy : ¬ G.Adj x y)
    {n m : Fin 7} {q z : V}
    (eq : G.Adj x q) (hqs : q ≠ s) (hqn : T.a q = n)
    (hm : m ∉ T.U) (hsn : T.col.Missing s n)
    (hrn : T.b s ≠ n) (hrm : T.b s ≠ m)
    (hb : n ∉ T.Vpal ∨ m ∉ T.Vpal)
    (hsep : ¬ (T.col.twoColour n m).Reachable z q ∨
      ¬ (T.col.twoColour n m).Reachable z s) :
    ¬ (T.col.twoColour n m).Reachable z q ∧
      ¬ (T.col.twoColour n m).Reachable z s := by
  classical
  have hne : n ≠ m := fun h => hm (hqn.trans h ▸ T.a_mem_U eq hqs)
  let S := T.exchanged n m z (.inr hm) hb
  have hsB : S.b s = T.b s := T.moved_fixed hrn hrm
  have left (hq : (T.col.twoColour n m).Reachable z q)
      (hs : ¬ (T.col.twoColour n m).Reachable z s) : False := by
    have hmissing : S.col.Missing s n :=
      (T.col.missing_kempeSwap_of_not_reachable n m n z s hs).2 hsn
    have hnu := T.exchanged_unused_of_reached eq hqs hqn hm hb hne hq
    exact hc.no_seven_colour (S.restore ex ey hxy n hmissing hnu (by rw [hsB]; exact hrn.symm))
  have right (hq : ¬ (T.col.twoColour n m).Reachable z q)
      (hs : (T.col.twoColour n m).Reachable z s) : False := by
    have hmissing : S.col.Missing s m :=
      (T.col.missing_kempeSwap n m m z s hs).2 (by rw [Equiv.swap_apply_right]; exact hsn)
    have hmu := T.exchanged_unused_of_not_reached eq hqs hqn hm hb hq
    exact hc.no_seven_colour (S.restore ex ey hxy m hmissing hmu (by rw [hsB]; exact hrm.symm))
  rcases hsep with h | h
  · exact ⟨h, right h⟩
  · exact ⟨fun hq => left hq h,h⟩

/-- R66 shared_six.tex: one occupied y-token slides to a vacant
position across N,M. Every x assignment and the entire missing
palette at s are protected, as are all other colour vacancies.
No assumption about the number of additional common rows. -/
theorem transfer (hc : SevenCritical G)
    (ex : G.Adj x s) (ey : G.Adj y s) (hxy : ¬ G.Adj x y)
    {n m : Fin 7} (hn : n ∈ T.U) (hm : m ∉ T.U)
    (hsn : T.col.Missing s n) (hrn : T.b s ≠ n) (hrm : T.b s ≠ m)
    {p : V} (ep : G.Adj y p)
    (hp : T.b p = n ∨ T.b p = m)
    (hd : Equiv.swap n m (T.b p) ∉ T.Vpal) :
    ∃ S : DoubleStarTable G x y s,
      (∀ v, G.Adj x v → v ≠ s → S.a v = T.a v) ∧
      (∀ v, G.Adj y v → S.b v = if v = p then Equiv.swap n m (T.b p) else T.b v) ∧
      (∀ c, S.col.Missing s c ↔ T.col.Missing s c) ∧
      (∀ v c, c ≠ n → c ≠ m → (S.col.Missing v c ↔ T.col.Missing v c)) := by
  classical
  have hne : n ≠ m := fun h => hm (h ▸ hn)
  have hsm := T.unassigned_present hc ex ey hxy hm hrm.symm
  obtain ⟨q,eq,hqs,hqn⟩ := T.U_row hn
  let d := Equiv.swap n m (T.b p)
  have hd' : d = n ∨ d = m := by
    rcases hp with h | h
    · right; simp [d,h]
    · left; simp [d,h]
  have hb : n ∉ T.Vpal ∨ m ∉ T.Vpal := by
    rcases hp with h | h
    · right; simpa [h] using hd
    · left; simpa [h] using hd
  have hps : p ≠ s := by intro h; subst p; exact hp.elim hrn hrm
  have oldnew : (T.b p = n ∧ d = m) ∨ (T.b p = m ∧ d = n) := by
    rcases hp with h | h
    · exact .inl ⟨h,by simp [d,h]⟩
    · exact .inr ⟨h,by simp [d,h]⟩
  have hother (v : V) (ev : G.Adj y v) (hv : v ≠ p) :
      T.b v ≠ n ∧ T.b v ≠ m := by
    have hh := T.b_inj v p ev ep hv
    rcases oldnew with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact ⟨fun h => hh (h.trans ha.symm),fun h => hd (show d ∈ T.Vpal from (h.trans hb.symm) ▸ T.b_mem_V ev)⟩
    · exact ⟨fun h => hd (show d ∈ T.Vpal from (h.trans hb.symm) ▸ T.b_mem_V ev),fun h => hh (h.trans ha.symm)⟩
  have hpq_or (he : p = q) : T.b p = m ∧ d = n := by
    rcases oldnew with h | h
    · have hex : G.Adj x p := he.symm ▸ eq
      have h := T.compatible p hex ep hps (show T.a p = T.b p from (he.symm ▸ hqn : T.a p = n).trans h.1.symm)
      exact False.elim h
    · exact h
  by_cases hpd : T.col.Missing p d
  · have hcomp : G.Adj x p → p ≠ s → T.a p ≠ d := by
      intro epX hpS h
      have hdN : d = n := by
        rcases hd' with he | he
        · exact he
        · exact False.elim (hm ((h.trans he) ▸ T.a_mem_U epX hpS))
      have hpq : p = q := by
        by_contra hnq
        exact T.a_inj p q epX eq hpS hqs hnq (h.trans (hdN.trans hqn.symm))
      have hmP : T.col.Missing p m := by rw [← (hpq_or hpq).1]; exact T.b_missing p ep
      have hnP : T.col.Missing p n := by rw [← hdN]; exact hpd
      have hsep : ¬ (T.col.twoColour n m).Reachable s q := by
        intro hl
        have hl' : (T.col.twoColour n m).Reachable p s := hpq.symm ▸ hl.symm
        exact hps (isolated_of_two_missing T.col hnP hmP hl').symm
      exact (T.exchange_avoids hc ex ey hxy eq hqs hqn hm hsn hrn hrm hb (.inl hsep)).2 SimpleGraph.Reachable.rfl
    let S := T.reselected p ep d hpd hd hcomp
    exact ⟨S,fun _ _ _ => rfl,fun _ _ => rfl,fun _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
  · have hpq : p ≠ q := by
      intro h
      have hdN := (hpq_or h).2
      have hqM : T.col.Missing q n := hqn ▸ T.a_missing q eq hqs
      have hpM : T.col.Missing p n := h.symm ▸ hqM
      exact hpd (hdN.symm ▸ hpM)
    have endp : ∃! w, (T.col.twoColour n m).Adj p w := by
      have hmp := T.b_missing p ep
      rcases oldnew with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact endpoint_of_missing_present T.col (ha ▸ hmp) (hb ▸ hpd)
      · exact endpoint_of_present_missing T.col (hb ▸ hpd) (ha ▸ hmp)
    have hqnM : T.col.Missing q n := hqn ▸ T.a_missing q eq hqs
    have hsep : ¬ (T.col.twoColour n m).Reachable p q ∨
        ¬ (T.col.twoColour n m).Reachable p s := by
      by_cases hq : T.col.Missing q m
      · exact .inl (fun h => hpq (isolated_of_two_missing T.col hqnM hq h.symm))

      · by_cases hl : (T.col.twoColour n m).Reachable p q
        · exact .inr (T.col.three_kempe_ends_separate hpq hps hqs endp
            (endpoint_of_missing_present T.col hqnM hq)
            (endpoint_of_missing_present T.col hsn hsm) hl)
        · exact .inl hl
    obtain ⟨ha,hs⟩ := T.exchange_avoids hc ex ey hxy eq hqs hqn hm hsn hrn hrm hb hsep
    let S := T.exchanged n m p (.inr hm) hb
    refine ⟨S,?_,?_,?_,?_⟩
    · intro v ev hv
      change T.moved n m p T.a v = T.a v
      by_cases h : v = q
      · subst v; simp [moved,ha]
      · exact T.other_a_fixed eq hqs hqn ev hv h hm
    · intro v ev
      change T.moved n m p T.b v = _
      by_cases h : v = p
      · subst v; simp [moved,SimpleGraph.Reachable.rfl]
      · rw [if_neg h]
        exact T.moved_fixed (hother v ev h).1 (hother v ev h).2
    · intro c
      exact T.col.missing_kempeSwap_of_not_reachable n m c p s hs
    · intro v c hn' hm'
      exact AuditReceiver.kempe_missing_fixed_iff T.col n m c p v hn' hm'

end DoubleStarTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.DoubleStarTable.exchange_avoids
#print axioms Main7A2.AuditSpecial.DoubleStarTable.transfer
