import Main7A2.AuditR78R66DoubleStarRestore
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace DoubleStarTable
variable {x y s : V} (T : DoubleStarTable G x y s)

theorem a_mem_U {v : V} (ev : G.Adj x v) (hvs : v ≠ s) : T.a v ∈ T.U :=
  mem_image.mpr ⟨v,mem_erase.mpr ⟨hvs,(G.mem_neighborFinset x v).2 ev⟩,rfl⟩

theorem b_mem_V {v : V} (ev : G.Adj y v) : T.b v ∈ T.Vpal :=
  mem_image.mpr ⟨v,(G.mem_neighborFinset y v).2 ev,rfl⟩

theorem U_row {c : Fin 7} (hc : c ∈ T.U) :
    ∃ v, G.Adj x v ∧ v ≠ s ∧ T.a v = c := by
  obtain ⟨v,hv,he⟩ := mem_image.mp hc
  exact ⟨v,(G.mem_neighborFinset x v).1 (mem_erase.mp hv).2,(mem_erase.mp hv).1,he⟩

theorem V_row {c : Fin 7} (hc : c ∈ T.Vpal) :
    ∃ v, G.Adj y v ∧ T.b v = c := by
  obtain ⟨v,hv,he⟩ := mem_image.mp hc
  exact ⟨v,(G.mem_neighborFinset y v).1 hv,he⟩

/-- The physical colour permutation is applied to every assignment
at a reached row, including both assignments at a common row. -/
def moved (n m : Fin 7) (z : V) (f : V → Fin 7) (v : V) : Fin 7 :=
  if (T.col.twoColour n m).Reachable z v then Equiv.swap n m (f v) else f v

theorem moved_fixed {n m : Fin 7} {z v : V} {f : V → Fin 7}
    (hn : f v ≠ n) (hm : f v ≠ m) :
    T.moved n m z f v = f v := by
  unfold moved
  split_ifs with h
  · exact Equiv.swap_apply_of_ne_of_ne hn hm
  · rfl

/-- Crossing an occupied and an unoccupied position cannot create
an owner collision, even when only one row is reached. -/
theorem moved_ne (n m : Fin 7) (z : V) (f : V → Fin 7) {v w : V}
    (hne : f v ≠ f w)
    (hnm : ¬ (f v = n ∧ f w = m))
    (hmn : ¬ (f v = m ∧ f w = n)) :
    T.moved n m z f v ≠ T.moved n m z f w := by
  classical
  unfold moved
  split_ifs with hv hw hw
  · exact fun h => hne ((Equiv.swap n m).injective h)
  · intro h
    by_cases hn : f v = n
    · exact hnm ⟨hn,by simpa [hn] using h.symm⟩
    · by_cases hm : f v = m
      · exact hmn ⟨hm,by simpa [hm] using h.symm⟩
      · exact hne ((Equiv.swap_apply_of_ne_of_ne hn hm).symm.trans h)
  · intro h
    by_cases hn : f w = n
    · exact hmn ⟨by simpa [hn] using h,hn⟩
    · by_cases hm : f w = m
      · exact hnm ⟨by simpa [hm] using h,hm⟩
      · exact hne (h.trans (Equiv.swap_apply_of_ne_of_ne hn hm))
  · exact hne

/-- Every full physical exchange of two colours with at most one
occupied owner position preserves a valid partial double-star table. -/
def exchanged (n m : Fin 7) (z : V)
    (ha : n ∉ T.U ∨ m ∉ T.U) (hb : n ∉ T.Vpal ∨ m ∉ T.Vpal) :
    DoubleStarTable G x y s where
  col := T.col.kempeSwap n m z
  a := T.moved n m z T.a
  b := T.moved n m z T.b
  a_missing := by
    intro v ev hvs
    unfold moved
    split_ifs with h
    · apply (T.col.missing_kempeSwap n m _ z v h).2
      simpa using T.a_missing v ev hvs
    · exact (T.col.missing_kempeSwap_of_not_reachable n m _ z v h).2 (T.a_missing v ev hvs)
  b_missing := by
    intro v ev
    unfold moved
    split_ifs with h
    · apply (T.col.missing_kempeSwap n m _ z v h).2
      simpa using T.b_missing v ev
    · exact (T.col.missing_kempeSwap_of_not_reachable n m _ z v h).2 (T.b_missing v ev)
  a_inj := by
    intro v w ev ew hv hw hne
    apply T.moved_ne n m z T.a (T.a_inj v w ev ew hv hw hne)
    · rintro ⟨h1,h2⟩
      exact ha.elim (fun h => h (h1 ▸ T.a_mem_U ev hv)) (fun h => h (h2 ▸ T.a_mem_U ew hw))
    · rintro ⟨h1,h2⟩
      exact ha.elim (fun h => h (h2 ▸ T.a_mem_U ew hw)) (fun h => h (h1 ▸ T.a_mem_U ev hv))
  b_inj := by
    intro v w ev ew hne
    apply T.moved_ne n m z T.b (T.b_inj v w ev ew hne)
    · rintro ⟨h1,h2⟩
      exact hb.elim (fun h => h (h1 ▸ T.b_mem_V ev)) (fun h => h (h2 ▸ T.b_mem_V ew))
    · rintro ⟨h1,h2⟩
      exact hb.elim (fun h => h (h2 ▸ T.b_mem_V ew)) (fun h => h (h1 ▸ T.b_mem_V ev))
  compatible := by
    intro v ev ew hv
    unfold moved
    split_ifs with h
    · exact fun he => T.compatible v ev ew hv ((Equiv.swap n m).injective he)
    · exact T.compatible v ev ew hv

/-- A legal re-selection at one physical y-row requires the new
colour to be unused at y and different from its x-label. -/
def reselected (p : V) (ep : G.Adj y p) (d : Fin 7)
    (hd : T.col.Missing p d) (hn : d ∉ T.Vpal)
    (hcompat : G.Adj x p → p ≠ s → T.a p ≠ d) :
    DoubleStarTable G x y s where
  col := T.col
  a := T.a
  b := fun v => if v = p then d else T.b v
  a_missing := T.a_missing
  b_missing := by
    intro v ev
    by_cases h : v = p
    · subst v; simpa using hd
    · simpa [h] using T.b_missing v ev
  a_inj := T.a_inj
  b_inj := by
    intro v w ev ew hne
    by_cases hv : v = p
    · subst v
      intro h
      exact hn (show d ∈ T.Vpal from (by simpa [hne.symm] using h : d = T.b w).symm ▸ T.b_mem_V ew)
    · by_cases hw : w = p
      · subst w
        intro h
        exact hn (show d ∈ T.Vpal from (by simpa [hv] using h : T.b v = d) ▸ T.b_mem_V ev)
      · simpa [hv,hw] using T.b_inj v w ev ew hne
  compatible := by
    intro v ev ew hv
    by_cases h : v = p
    · subst v; simpa using hcompat ev hv
    · simpa [h] using T.compatible v ev ew hv

end DoubleStarTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.DoubleStarTable.exchanged
#print axioms Main7A2.AuditSpecial.DoubleStarTable.reselected
