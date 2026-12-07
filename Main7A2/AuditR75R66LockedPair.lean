import Main7.FanAdjacency
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V}

private theorem endpoint_of_missing_present (φ : ProperEdgeColouring H 7)
    {a b : Fin 7} {v : V} (ha : φ.Missing v a) (hb : ¬ φ.Missing v b) :
    ∃! w, (φ.twoColour a b).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hb
  refine ⟨w,⟨e,Or.inr he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · exact (ha f hf).elim
  · by_contra hn
    exact φ.proper f e hn (hf.trans he.symm)

private theorem endpoint_of_present_missing (φ : ProperEdgeColouring H 7)
    {a b : Fin 7} {v : V} (ha : ¬ φ.Missing v a) (hb : φ.Missing v b) :
    ∃! w, (φ.twoColour a b).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing ha
  refine ⟨w,⟨e,Or.inl he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · by_contra hn
    exact φ.proper f e hn (hf.trans he.symm)
  · exact (hb f hf).elim


private theorem kempe_missing_fixed_iff (φ : ProperEdgeColouring H 7) (a b g : Fin 7) (z v : V)
    (hga : g ≠ a) (hgb : g ≠ b) :
    (φ.kempeSwap a b z).Missing v g ↔ φ.Missing v g := by
  by_cases h : (φ.twoColour a b).Reachable z v
  · rw [φ.missing_kempeSwap a b g z v h,Equiv.swap_apply_of_ne_of_ne hga hgb]
  · exact φ.missing_kempeSwap_of_not_reachable a b g z v h


/-- R66 Lemma O.1: exactly two specified locked supports suffice.
The exterior tip need only have a missing colour, not a unique one. -/
structure LockedPair (H : SimpleGraph V) where
  support : Fin 3 → V
  tip : Fin 3 → V
  inj : Function.Injective support
  tip_away : ∀ i, i ≠ 2 → ∀ j, tip i ≠ support j
  edge : ∀ i, i ≠ 2 → H.Adj (support i) (tip i)
  missing_support : ∀ (φ : ProperEdgeColouring H 7) i,
    ∃ m, ∀ d, φ.Missing (support i) d ↔ d = m
  missing_tip : ∀ (φ : ProperEdgeColouring H 7) i, i ≠ 2 → ∃ m, φ.Missing (tip i) m
  no_distinct : ∀ (φ : ProperEdgeColouring H 7) {i j k : Fin 3},
    i ≠ j → i ≠ k → j ≠ k → ∀ {a b c : Fin 7},
    φ.Missing (support i) a → φ.Missing (support j) b →
    φ.Missing (support k) c → a ≠ b → a ≠ c → b ≠ c → False
  repeated : ∀ (φ : ProperEdgeColouring H 7) {i j k : Fin 3},
    i ≠ j → i ≠ k → j ≠ k → ∀ (hi : i ≠ 2) {a b : Fin 7},
    a ≠ b → φ.Missing (support i) a → φ.Missing (support j) a →
    φ.Missing (support k) b → φ.colour (edge i hi) = b

namespace LockedPair
variable (R : LockedPair H)
include R

private theorem unique_present {φ : ProperEdgeColouring H 7} {i : Fin 3}
    {a b : Fin 7} (ha : φ.Missing (R.support i) a) (hab : a ≠ b) :
    ¬ φ.Missing (R.support i) b := by
  obtain ⟨m,hm⟩ := R.missing_support φ i
  exact fun hb => hab (((hm a).1 ha).trans ((hm b).1 hb).symm)

omit R in
private theorem swap_missing {φ : ProperEdgeColouring H 7} {a b : Fin 7}
    {r v : V} (h : (φ.twoColour a b).Reachable r v)
    (ha : φ.Missing v a) : (φ.kempeSwap a b r).Missing v b :=
  (φ.missing_kempeSwap a b b r v h).2 (by rw [Equiv.swap_apply_right]; exact ha)

omit R in
private theorem swap_missing_rev {φ : ProperEdgeColouring H 7} {a b : Fin 7}
    {r v : V} (h : (φ.twoColour a b).Reachable r v)
    (hb : φ.Missing v b) : (φ.kempeSwap a b r).Missing v a :=
  (φ.missing_kempeSwap a b a r v h).2 (by rw [Equiv.swap_apply_left]; exact hb)

omit R in
private theorem fixed_colour {φ : ProperEdgeColouring H 7} {a b : Fin 7}
    {r v w : V} (e : H.Adj v w) (ha : φ.colour e ≠ a) (hb : φ.colour e ≠ b) :
    (φ.kempeSwap a b r).colour e = φ.colour e := by
  by_cases hr : (φ.twoColour a b).Reachable r v
  · rw [φ.kempeSwap_colour_of_reachable a b e hr,Equiv.swap_apply_of_ne_of_ne ha hb]
  · exact φ.kempeSwap_colour_of_not_reachable a b e hr

omit R in
private theorem covers {i j k l : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    l = i ∨ l = j ∨ l = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all

theorem no_all_equal (φ : ProperEdgeColouring H 7) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {a : Fin 7}
    (hi : φ.Missing (R.support i) a) (hj : φ.Missing (R.support j) a)
    (hk : φ.Missing (R.support k) a) : False := by
  classical
  have hall (l : Fin 3) : φ.Missing (R.support l) a := by
    rcases covers (l := l) hij hik hjk with rfl | rfl | rfl <;> assumption
  let i : Fin 3 := 0
  let j : Fin 3 := 1
  let k : Fin 3 := 2
  have hi2 : i ≠ 2 := by decide
  have hj2 : j ≠ 2 := by decide
  have hij : i ≠ j := by decide
  have hik : i ≠ k := by decide
  have hjk : j ≠ k := by decide
  have hi := hall i
  have hj := hall j
  have hk := hall k
  let C : Finset (Fin 7) := {a,φ.colour (R.edge i hi2),φ.colour (R.edge j hj2)}
  have hC : C.card ≤ 3 := by
    dsimp [C]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by simp)) 1)
  obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card
    (show C.card < (univ : Finset (Fin 7)).card by simp; omega)
  have hda : d ≠ a := fun h => hd (by simp [C,h])
  have hdi : d ≠ φ.colour (R.edge i hi2) := fun h => hd (by simp [C,h])
  have hdj : d ≠ φ.colour (R.edge j hj2) := fun h => hd (by simp [C,h])
  let ψ := φ.kempeSwap a d (R.support k)
  have hk' : ψ.Missing (R.support k) d := swap_missing SimpleGraph.Reachable.rfl hk
  have fi := fixed_colour (r := R.support k) (R.edge i hi2) (hi (R.edge i hi2)) hdi.symm
  have fj := fixed_colour (r := R.support k) (R.edge j hj2) (hj (R.edge j hj2)) hdj.symm
  by_cases hri : (φ.twoColour a d).Reachable (R.support k) (R.support i)
  · have hrj : ¬ (φ.twoColour a d).Reachable (R.support k) (R.support j) :=
      φ.three_kempe_ends_separate (R.inj.ne hik.symm) (R.inj.ne hjk.symm) (R.inj.ne hij)
        (endpoint_of_missing_present φ hk (R.unique_present hk hda.symm))
        (endpoint_of_missing_present φ hi (R.unique_present hi hda.symm))
        (endpoint_of_missing_present φ hj (R.unique_present hj hda.symm)) hri
    have hi' : ψ.Missing (R.support i) d := swap_missing hri hi
    have hj' := (φ.missing_kempeSwap_of_not_reachable a d a _ _ hrj).2 hj
    exact hi (R.edge i hi2) (fi.symm.trans (R.repeated ψ hik hij hjk.symm hi2 hda hi' hk' hj'))
  · have hi' := (φ.missing_kempeSwap_of_not_reachable a d a _ _ hri).2 hi
    by_cases hrj : (φ.twoColour a d).Reachable (R.support k) (R.support j)
    · have hj' : ψ.Missing (R.support j) d := swap_missing hrj hj
      exact hj (R.edge j hj2) (fj.symm.trans (R.repeated ψ hjk hij.symm hik.symm hj2 hda hj' hk' hi'))
    · have hj' := (φ.missing_kempeSwap_of_not_reachable a d a _ _ hrj).2 hj
      exact hdi (fi.symm.trans (R.repeated ψ hij hik hjk hi2 hda.symm hi' hj' hk')).symm

/-- In every two-plus-one pattern the singleton's specified edge
must use the repeated missing colour. -/
theorem singleton_edge (φ : ProperEdgeColouring H 7) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {a b : Fin 7}
    (hlock : k ≠ 2) (hab : a ≠ b) (hi : φ.Missing (R.support i) a)
    (hj : φ.Missing (R.support j) a) (hk : φ.Missing (R.support k) b) :
    φ.colour (R.edge k hlock) = a := by
  classical
  let ψ := φ.kempeSwap a b (R.support k)
  have hk' : ψ.Missing (R.support k) a := swap_missing_rev SimpleGraph.Reachable.rfl hk
  have changeK : ψ.colour (R.edge k hlock) = Equiv.swap a b (φ.colour (R.edge k hlock)) :=
    φ.kempeSwap_colour_of_reachable a b (R.edge k hlock) SimpleGraph.Reachable.rfl
  have finish (h : ψ.colour (R.edge k hlock) = b) : φ.colour (R.edge k hlock) = a := by
    have he := congrArg (Equiv.swap a b) (changeK.symm.trans h)
    simpa only [Equiv.swap_apply_self,Equiv.swap_apply_right] using he
  by_cases hri : (φ.twoColour a b).Reachable (R.support k) (R.support i)
  · have hrj : ¬ (φ.twoColour a b).Reachable (R.support k) (R.support j) :=
      φ.three_kempe_ends_separate (R.inj.ne hik.symm) (R.inj.ne hjk.symm) (R.inj.ne hij)
        (endpoint_of_present_missing φ (R.unique_present hk hab.symm) hk)
        (endpoint_of_missing_present φ hi (R.unique_present hi hab))
        (endpoint_of_missing_present φ hj (R.unique_present hj hab)) hri
    have hi' : ψ.Missing (R.support i) b := swap_missing hri hi
    have hj' := (φ.missing_kempeSwap_of_not_reachable a b a _ _ hrj).2 hj
    exact finish (R.repeated ψ hjk.symm hik.symm hij.symm hlock hab hk' hj' hi')
  · have hi' := (φ.missing_kempeSwap_of_not_reachable a b a _ _ hri).2 hi
    by_cases hrj : (φ.twoColour a b).Reachable (R.support k) (R.support j)
    · have hj' : ψ.Missing (R.support j) b := swap_missing hrj hj
      exact finish (R.repeated ψ hik.symm hjk.symm hij hlock hab hk' hi' hj')
    · have hj' := (φ.missing_kempeSwap_of_not_reachable a b a _ _ hrj).2 hj
      exact False.elim (R.no_all_equal ψ hij hik hjk hi' hj' hk')

/-- No two-plus-one pattern can coexist with a specified locked singleton. This uses only complete physical Kempe components. -/
theorem no_locked_singleton (φ : ProperEdgeColouring H 7) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {a b : Fin 7}
    (hlock : k ≠ 2) (hab : a ≠ b) (hi : φ.Missing (R.support i) a)
    (hj : φ.Missing (R.support j) a) (hk : φ.Missing (R.support k) b) : False := by
  classical
  have hcol := R.singleton_edge φ hij hik hjk hlock hab hi hj hk
  have tipA : ¬ φ.Missing (R.tip k) a := fun h => h (R.edge k hlock).symm
    ((φ.symmetric (R.edge k hlock).symm).trans hcol)
  have tipD (d : Fin 7) (hda : d ≠ a) (hdb : d ≠ b) :
      ¬ φ.Missing (R.tip k) d := by
    intro hd
    let ψ := φ.kempeSwap a d (R.support i)
    have hi' : ψ.Missing (R.support i) d := swap_missing SimpleGraph.Reachable.rfl hi
    have hk' : ψ.Missing (R.support k) b :=
      (kempe_missing_fixed_iff φ a d b (R.support i) (R.support k) hab.symm hdb.symm).2 hk
    have hrj : (φ.twoColour a d).Reachable (R.support i) (R.support j) := by
      by_contra hn
      have hj' := (φ.missing_kempeSwap_of_not_reachable a d a _ _ hn).2 hj
      exact R.no_distinct ψ hij hik hjk hi' hj' hk' hda hdb hab
    have hj' : ψ.Missing (R.support j) d := swap_missing hrj hj
    have hnew := R.singleton_edge ψ hij hik hjk hlock hdb hi' hj' hk'
    have hrk : (φ.twoColour a d).Reachable (R.support i) (R.support k) := by
      by_contra hn
      have he := φ.kempeSwap_colour_of_not_reachable a d (R.edge k hlock) hn
      exact hda (hnew.symm.trans (he.trans hcol))
    have hrT : (φ.twoColour a d).Reachable (R.support i) (R.tip k) :=
      hrk.trans (show (φ.twoColour a d).Adj (R.support k) (R.tip k) from
        ⟨R.edge k hlock,.inl hcol⟩).reachable
    exact φ.three_kempe_ends_separate (R.inj.ne hij) (R.tip_away k hlock i).symm (R.tip_away k hlock j).symm
      (endpoint_of_missing_present φ hi (R.unique_present hi hda.symm))
      (endpoint_of_missing_present φ hj (R.unique_present hj hda.symm))
      (endpoint_of_present_missing φ tipA hd) hrj hrT
  obtain ⟨m,hm⟩ := R.missing_tip φ k hlock
  have hmb : m = b := by
    by_contra hn
    have hma : m ≠ a := fun h => tipA (h ▸ hm)
    exact tipD m hma hn hm
  have htb : φ.Missing (R.tip k) b := hmb ▸ hm
  let ψ := φ.kempeSwap a b (R.support k)
  have hlink : (φ.twoColour a b).Reachable (R.support k) (R.tip k) :=
    (show (φ.twoColour a b).Adj (R.support k) (R.tip k) from ⟨R.edge k hlock,.inl hcol⟩).reachable
  have hri : ¬ (φ.twoColour a b).Reachable (R.support k) (R.support i) :=
    φ.three_kempe_ends_separate (R.tip_away k hlock k).symm (R.inj.ne hik.symm) (R.tip_away k hlock i)
      (endpoint_of_present_missing φ (R.unique_present hk hab.symm) hk)
      (endpoint_of_present_missing φ tipA htb)
      (endpoint_of_missing_present φ hi (R.unique_present hi hab)) hlink
  have hrj : ¬ (φ.twoColour a b).Reachable (R.support k) (R.support j) :=
    φ.three_kempe_ends_separate (R.tip_away k hlock k).symm (R.inj.ne hjk.symm) (R.tip_away k hlock j)
      (endpoint_of_present_missing φ (R.unique_present hk hab.symm) hk)
      (endpoint_of_present_missing φ tipA htb)
      (endpoint_of_missing_present φ hj (R.unique_present hj hab)) hlink
  exact R.no_all_equal ψ hij hik hjk
    ((φ.missing_kempeSwap_of_not_reachable a b a _ _ hri).2 hi)
    ((φ.missing_kempeSwap_of_not_reachable a b a _ _ hrj).2 hj)
    (swap_missing_rev SimpleGraph.Reachable.rfl hk)

/-- If the singleton is the unlocked support, its exchange makes
one of the locked supports the singleton. -/
theorem no_two_plus_one (φ : ProperEdgeColouring H 7) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {a b : Fin 7}
    (hab : a ≠ b) (hi : φ.Missing (R.support i) a)
    (hj : φ.Missing (R.support j) a) (hk : φ.Missing (R.support k) b) : False := by
  classical
  by_cases hlock : k ≠ 2
  · exact R.no_locked_singleton φ hij hik hjk hlock hab hi hj hk
  have hki : i ≠ 2 := by intro h; exact hik (h.trans (not_ne_iff.mp hlock).symm)
  have hkj : j ≠ 2 := by intro h; exact hjk (h.trans (not_ne_iff.mp hlock).symm)
  let ψ := φ.kempeSwap a b (R.support k)
  have hk' : ψ.Missing (R.support k) a := swap_missing_rev SimpleGraph.Reachable.rfl hk
  by_cases hri : (φ.twoColour a b).Reachable (R.support k) (R.support i)
  · have hrj : ¬ (φ.twoColour a b).Reachable (R.support k) (R.support j) :=
      φ.three_kempe_ends_separate (R.inj.ne hik.symm) (R.inj.ne hjk.symm) (R.inj.ne hij)
        (endpoint_of_present_missing φ (R.unique_present hk hab.symm) hk)
        (endpoint_of_missing_present φ hi (R.unique_present hi hab))
        (endpoint_of_missing_present φ hj (R.unique_present hj hab)) hri
    have hi' : ψ.Missing (R.support i) b := swap_missing hri hi
    have hj' := (φ.missing_kempeSwap_of_not_reachable a b a _ _ hrj).2 hj
    exact R.no_locked_singleton ψ hjk hij.symm hik.symm hki hab hj' hk' hi'
  · have hi' := (φ.missing_kempeSwap_of_not_reachable a b a _ _ hri).2 hi
    by_cases hrj : (φ.twoColour a b).Reachable (R.support k) (R.support j)
    · have hj' : ψ.Missing (R.support j) b := swap_missing hrj hj
      exact R.no_locked_singleton ψ hik hij hjk.symm hkj hab hi' hk' hj'
    · have hj' := (φ.missing_kempeSwap_of_not_reachable a b a _ _ hrj).2 hj
      exact R.no_all_equal ψ hij hik hjk hi' hj' hk'

theorem impossible (φ : ProperEdgeColouring H 7) : False := by
  classical
  obtain ⟨a,ha⟩ := R.missing_support φ 0
  obtain ⟨b,hb⟩ := R.missing_support φ 1
  obtain ⟨c,hc⟩ := R.missing_support φ 2
  have ha' := (ha a).2 rfl
  have hb' := (hb b).2 rfl
  have hc' := (hc c).2 rfl
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c
    · subst c
      exact R.no_all_equal φ (by decide) (by decide) (by decide) ha' hb' hc'
    · exact R.no_two_plus_one φ (by decide) (by decide) (by decide) hac ha' hb' hc'
  · by_cases hac : a = c
    · subst c
      exact R.no_two_plus_one φ (by decide) (by decide) (by decide) hab ha' hc' hb'
    · by_cases hbc : b = c
      · subst c
        exact R.no_two_plus_one φ (by decide) (by decide) (by decide) (Ne.symm hab) hb' hc' ha'
      · exact R.no_distinct φ (by decide) (by decide) (by decide) ha' hb' hc' hab hac hbc

end LockedPair
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.LockedPair.no_all_equal
#print axioms Main7A2.AuditSpecial.LockedPair.singleton_edge
#print axioms Main7A2.AuditSpecial.LockedPair.no_locked_singleton
#print axioms Main7A2.AuditSpecial.LockedPair.impossible
