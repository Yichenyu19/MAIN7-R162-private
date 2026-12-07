import Main7A2.TightRootSwap
open Main7 Finset
namespace Main7A2.TightPalette
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {k : ℕ} {x y : V}

/-- All three edges are on one actual deleted-root graph. -/
structure LongPath (G : SimpleGraph V) (x y : V) where
  r : V
  s : V
  t : V
  root : G.Adj x y
  first : (FanRoot G x y).Adj y r
  middle : (FanRoot G x y).Adj r s
  last : (FanRoot G x y).Adj t s
  ys : y ≠ s
  rt : r ≠ t
  tx : t ≠ x
  ty : t ≠ y

namespace LongPath
variable (L : LongPath G x y) {A : Finset (Fin k)}

def c (T : Table G x y k A) : Fin k := T.col.colour L.first
def m (T : Table G x y k A) : Fin k := T.col.colour L.middle
def l (T : Table G x y k A) : Fin k := T.col.colour L.last

theorem c_mem (T : Table G x y k A) : L.c T ∈ A := stem_mem T L.first

theorem c_ne_m (T : Table G x y k A) : L.c T ≠ L.m T := by
  intro h
  exact T.col.proper L.first.symm L.middle L.ys ((T.col.symmetric L.first).symm.trans h)

theorem m_ne_l (T : Table G x y k A) : L.m T ≠ L.l T := by
  intro h
  exact T.col.proper L.middle.symm L.last.symm L.rt
    ((T.col.symmetric L.middle).symm.trans (h.trans (T.col.symmetric L.last)))

theorem l_present (T : Table G x y k A) : ¬ T.col.Missing L.t (L.l T) :=
  fun h => h L.last rfl

theorem missing_spare (T : Table G x y k A) (ht : G.degree L.t + 3 ≤ k) :
    ∃ p, T.col.Missing L.t p ∧ p ≠ L.c T ∧ p ≠ L.m T := by
  classical
  let M := T.col.retainedMissing univ L.t
  have hn := T.col.degree_add_fanMissing L.root L.t
  simp only [L.tx,L.ty,or_self,ite_false,Nat.add_zero] at hn
  change G.degree L.t + M.card = k at hn
  have hcard : ({L.c T,L.m T} : Finset (Fin k)).card = 2 := by simp [L.c_ne_m T]
  obtain ⟨p,hp,hnp⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({L.c T,L.m T} : Finset (Fin k)).card < M.card by omega)
  exact ⟨p,(Finset.mem_filter.mp hp).2,fun h => hnp (by simp [h]),fun h => hnp (by simp [h])⟩

theorem complement_spare (T : Table G x y k A) (hy : G.degree y < k) :
    ∃ b, b ∉ A ∧ b ≠ L.m T := by
  classical
  let M := T.col.retainedMissing univ y
  have hn := T.col.degree_add_fanMissing L.root y
  simp only [or_true,ite_true] at hn
  change G.degree y + M.card = k+1 at hn
  obtain ⟨b,hb,hnb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({L.m T} : Finset (Fin k)).card < M.card by simp; omega)
  exact ⟨b,(T.missY b).1 (Finset.mem_filter.mp hb).2,fun h => hnb (by simp [h])⟩

/-- Introduce a spare missing colour of the second root palette
without changing any path colour or any missing colour at t.
The first and middle palette membership stay fixed. -/
theorem spare_B_missing (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    (ht : G.degree L.t + 3 ≤ k) (hy : G.degree y < k) :
    ∃ B : Finset (Fin k), ∃ U : Table G x y k B, ∃ b : Fin k,
      b ∉ B ∧ b ≠ L.c T ∧ b ≠ L.m T ∧ U.col.Missing L.t b ∧
      L.c U = L.c T ∧ L.m U = L.m T ∧ L.l U = L.l T ∧
      (∀ q, U.col.Missing L.t q ↔ T.col.Missing L.t q) ∧
      (L.m T ∈ B ↔ L.m T ∈ A) := by
  classical
  obtain ⟨p,hp,hpc,hpm⟩ := L.missing_spare T ht
  obtain ⟨b,hb,hbm⟩ := L.complement_spare T hy
  have hbc : b ≠ L.c T := fun h => hb (h ▸ L.c_mem T)
  by_cases hA : p ∈ A
  · by_cases hM : T.col.Missing L.t b
    · exact ⟨A,T,b,hb,hbc,hbm,hM,rfl,rfl,rfl,fun _ => Iff.rfl,Iff.rfl⟩
    · obtain ⟨B,U,hB,hm,hstar,hother,_⟩ :=
        root_swap_away T hG L.root.ne L.tx L.ty hA hb (.inl ⟨hp,hM⟩)
      refine ⟨B,U,p,?_,hpc,hpm,(hm p).2 hp,?_,?_,hstar _ L.last,hm,?_⟩
      · intro h
        have hh := (hB p).1 h
        rw [Equiv.swap_apply_left] at hh
        exact hb hh
      · exact hother _ _ L.first hpc.symm hbc.symm
      · exact hother _ _ L.middle hpm.symm hbm.symm
      · rw [hB,Equiv.swap_apply_of_ne_of_ne hpm.symm hbm.symm]
  · exact ⟨A,T,p,hA,hpc,hpm,hp,rfl,rfl,rfl,fun _ => Iff.rfl,Iff.rfl⟩

end LongPath
end Main7A2.TightPalette
