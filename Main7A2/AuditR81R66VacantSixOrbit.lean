import Main7A2.AuditR81R66AdjacentTailReduction
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
open NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V}

/-- A genuine star-deleted host, with three specified exterior edges.
The repeated-label axiom here is a hypothesis, to be discharged
by partial star restoration in the original graph. -/
structure VacantSixTriple (H : SimpleGraph V) where
  support : Fin 3 → V
  tip : Fin 3 → V
  inj : Function.Injective support
  six : Fin 3 → V
  six_away : ∀ i j, six i ≠ support j
  six_edge : ∀ i, H.Adj (support i) (six i)
  edge : ∀ i, H.Adj (support i) (tip i)
  missing_support : ∀ (φ : ProperEdgeColouring H 7) i,
    ∃ m, ∀ d, φ.Missing (support i) d ↔ d = m
  missing_six : ∀ (φ : ProperEdgeColouring H 7) i,
    ∃ m, ∀ d, φ.Missing (six i) d ↔ d = m
  no_distinct : ∀ (φ : ProperEdgeColouring H 7) {i j k : Fin 3},
    i ≠ j → i ≠ k → j ≠ k → ∀ {a b c : Fin 7},
    φ.Missing (support i) a → φ.Missing (support j) b →
    φ.Missing (support k) c → a ≠ b → a ≠ c → b ≠ c → False
  repeated : ∀ (φ : ProperEdgeColouring H 7) {i j k : Fin 3},
    i ≠ j → i ≠ k → j ≠ k → ∀ {a b : Fin 7},
    a ≠ b → φ.Missing (support i) a → φ.Missing (support j) a →
    φ.Missing (support k) b →
    φ.colour (edge i) = b ∧ φ.colour (edge j) = b
  repeated_vacancy : ∀ (φ : ProperEdgeColouring H 7) {i j k : Fin 3},
    i ≠ j → i ≠ k → j ≠ k → ∀ {a b : Fin 7},
    a ≠ b → φ.Missing (support i) a → φ.Missing (support j) a →
    φ.Missing (support k) b → φ.Missing (six i) b ∧ φ.Missing (six j) b

namespace VacantSixTriple
variable (R : VacantSixTriple H)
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

/-- An all-equal vacancy pattern cannot survive a colour
avoiding the three specified edge colours. -/
theorem no_all_equal (φ : ProperEdgeColouring H 7) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {a : Fin 7}
    (hi : φ.Missing (R.support i) a) (hj : φ.Missing (R.support j) a)
    (hk : φ.Missing (R.support k) a) : False := by
  classical
  let C : Finset (Fin 7) := {a,φ.colour (R.edge i),φ.colour (R.edge j),φ.colour (R.edge k)}
  have hC : C.card ≤ 4 := by
    dsimp [C]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (by simp)) 1)) 1)
  obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card
    (show C.card < (univ : Finset (Fin 7)).card by simp; omega)
  have hda : d ≠ a := fun h => hd (by simp [C,h])
  have hdi : d ≠ φ.colour (R.edge i) := fun h => hd (by simp [C,h])
  have hdj : d ≠ φ.colour (R.edge j) := fun h => hd (by simp [C,h])
  have hdk : d ≠ φ.colour (R.edge k) := fun h => hd (by simp [C,h])
  let ψ := φ.kempeSwap a d (R.support i)
  have hi' : ψ.Missing (R.support i) d := swap_missing SimpleGraph.Reachable.rfl hi
  have fi := fixed_colour (r := R.support i) (R.edge i) (hi (R.edge i)) hdi.symm
  have fj := fixed_colour (r := R.support i) (R.edge j) (hj (R.edge j)) hdj.symm
  have fk := fixed_colour (r := R.support i) (R.edge k) (hk (R.edge k)) hdk.symm
  by_cases hrj : (φ.twoColour a d).Reachable (R.support i) (R.support j)
  · have hrk : ¬ (φ.twoColour a d).Reachable (R.support i) (R.support k) :=
      φ.three_kempe_ends_separate (R.inj.ne hij) (R.inj.ne hik) (R.inj.ne hjk)
        (endpoint_of_missing_present φ hi (R.unique_present hi hda.symm))
        (endpoint_of_missing_present φ hj (R.unique_present hj hda.symm))
        (endpoint_of_missing_present φ hk (R.unique_present hk hda.symm)) hrj
    have hj' : ψ.Missing (R.support j) d := swap_missing hrj hj
    have hk' := (φ.missing_kempeSwap_of_not_reachable a d a _ _ hrk).2 hk
    have h := (R.repeated ψ hij hik hjk hda hi' hj' hk').1
    exact hi (R.edge i) (fi.symm.trans h)
  · have hj' := (φ.missing_kempeSwap_of_not_reachable a d a _ _ hrj).2 hj
    by_cases hrk : (φ.twoColour a d).Reachable (R.support i) (R.support k)
    · have hk' : ψ.Missing (R.support k) d := swap_missing hrk hk
      have h := (R.repeated ψ hik hij hjk.symm hda hi' hk' hj').1
      exact hi (R.edge i) (fi.symm.trans h)
    · have hk' := (φ.missing_kempeSwap_of_not_reachable a d a _ _ hrk).2 hk
      have h := (R.repeated ψ hjk hij.symm hik.symm hda.symm hj' hk' hi').1
      exact hdj (fj.symm.trans h).symm

/-- Two repeated supports must have the same six-tip. -/
theorem repeated_six_eq (φ : ProperEdgeColouring H 7) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {a b : Fin 7}
    (hab : a ≠ b) (hi : φ.Missing (R.support i) a)
    (hj : φ.Missing (R.support j) a) (hk : φ.Missing (R.support k) b) :
    R.six i = R.six j := by
  classical
  obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b}:Finset (Fin 7)).card < (univ : Finset (Fin 7)).card by rw [card_pair hab]; simp)
  have hda : d ≠ a := fun he => hd (by simp [he])
  have hdb : d ≠ b := fun he => hd (by simp [he])
  let ψ := φ.kempeSwap b d (R.support k)
  have hi' := (AuditReceiver.kempe_missing_fixed_iff φ b d a (R.support k) (R.support i) hab hda.symm).2 hi
  have hj' := (AuditReceiver.kempe_missing_fixed_iff φ b d a (R.support k) (R.support j) hab hda.symm).2 hj
  have hk' : ψ.Missing (R.support k) d := swap_missing SimpleGraph.Reachable.rfl hk
  obtain ⟨hsi,hsj⟩ := R.repeated_vacancy φ hij hik hjk hab hi hj hk
  obtain ⟨hsi',hsj'⟩ := R.repeated_vacancy ψ hij hik hjk hda.symm hi' hj' hk'
  have present (l : Fin 3) (hb : φ.Missing (R.six l) b) : ¬ φ.Missing (R.six l) d := by
    obtain ⟨m,hm⟩ := R.missing_six φ l
    exact fun h => hdb (((hm d).1 h).trans ((hm b).1 hb).symm)
  have hri : (φ.twoColour b d).Reachable (R.support k) (R.six i) := by
    by_contra hn
    exact present i hsi ((φ.missing_kempeSwap_of_not_reachable b d d _ _ hn).1 hsi')
  have hrj : (φ.twoColour b d).Reachable (R.support k) (R.six j) := by
    by_contra hn
    exact present j hsj ((φ.missing_kempeSwap_of_not_reachable b d d _ _ hn).1 hsj')
  by_contra hn
  exact φ.three_kempe_ends_separate (R.six_away i k).symm (R.six_away j k).symm hn
    (endpoint_of_missing_present φ hk (R.unique_present hk hdb.symm))
    (endpoint_of_missing_present φ hsi (present i hsi))
    (endpoint_of_missing_present φ hsj (present j hsj)) hri hrj

omit R in
private theorem pair_walk {K : SimpleGraph V} {u v z : V}
    (hu : ∀ w, K.Adj u w → w = v) (hv : ∀ w, K.Adj v w → w = u)
    {r : V} (p : K.Walk r z) (hr : r = u ∨ r = v) : z = u ∨ z = v := by
  induction p with
  | nil => exact hr
  | cons e p ih =>
    apply ih
    rcases hr with rfl | rfl
    · exact .inr (hu _ e)
    · exact .inl (hv _ e)

theorem no_two_plus_one (φ : ProperEdgeColouring H 7) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {a b : Fin 7}
    (hab : a ≠ b) (hi : φ.Missing (R.support i) a)
    (hj : φ.Missing (R.support j) a) (hk : φ.Missing (R.support k) b) : False := by
  classical
  have hijS := R.repeated_six_eq φ hij hik hjk hab hi hj hk
  let ψ := φ.kempeSwap a b (R.support k)
  have hk' : ψ.Missing (R.support k) a := swap_missing_rev SimpleGraph.Reachable.rfl hk
  have allS : R.six k = R.six i := by
    by_cases hri : (φ.twoColour a b).Reachable (R.support k) (R.support i)
    · have hrj := φ.three_kempe_ends_separate (R.inj.ne hik.symm) (R.inj.ne hjk.symm) (R.inj.ne hij)
        (endpoint_of_present_missing φ (R.unique_present hk hab.symm) hk)
        (endpoint_of_missing_present φ hi (R.unique_present hi hab))
        (endpoint_of_missing_present φ hj (R.unique_present hj hab)) hri
      have hi' : ψ.Missing (R.support i) b := swap_missing hri hi
      have hj' := (φ.missing_kempeSwap_of_not_reachable a b a _ _ hrj).2 hj
      exact (R.repeated_six_eq ψ hjk hij.symm hik.symm hab hj' hk' hi').symm.trans hijS.symm
    · have hi' := (φ.missing_kempeSwap_of_not_reachable a b a _ _ hri).2 hi
      by_cases hrj : (φ.twoColour a b).Reachable (R.support k) (R.support j)
      · have hj' : ψ.Missing (R.support j) b := swap_missing hrj hj
        exact (R.repeated_six_eq ψ hik hij hjk.symm hab hi' hk' hj').symm
      · have hj' := (φ.missing_kempeSwap_of_not_reachable a b a _ _ hrj).2 hj
        exact False.elim (R.no_all_equal ψ hij hik hjk hi' hj' hk')
  have htb : φ.Missing (R.six k) b := allS.symm ▸ (R.repeated_vacancy φ hij hik hjk hab hi hj hk).1
  let d := φ.colour (R.six_edge k)
  have hdb : d ≠ b := fun he => hk (R.six_edge k) he
  have hlink : (φ.twoColour b d).Adj (R.support k) (R.six k) := ⟨R.six_edge k,.inr rfl⟩
  have hu (w : V) (h : (φ.twoColour b d).Adj (R.support k) w) : w = R.six k := by
    obtain ⟨e,he|he⟩ := h
    · exact False.elim (hk e he)
    · by_contra hn
      exact φ.proper e (R.six_edge k) hn he
  have hv (w : V) (h : (φ.twoColour b d).Adj (R.six k) w) : w = R.support k := by
    obtain ⟨e,he|he⟩ := h
    · exact False.elim (htb e he)
    · by_contra hn
      exact φ.proper e (R.six_edge k).symm hn (he.trans (φ.symmetric (R.six_edge k)))
  have away (l : Fin 3) (hl : l ≠ k) : ¬ (φ.twoColour b d).Reachable (R.support k) (R.support l) := by
    rintro ⟨p⟩
    rcases pair_walk hu hv p (.inl rfl) with h|h
    · exact R.inj.ne hl h
    · exact R.six_away k l h.symm
  let ρ := φ.kempeSwap b d (R.support k)
  have hk'' : ρ.Missing (R.support k) d := swap_missing SimpleGraph.Reachable.rfl hk
  have hi'' := (φ.missing_kempeSwap_of_not_reachable b d a _ _ (away i hik)).2 hi
  have hj'' := (φ.missing_kempeSwap_of_not_reachable b d a _ _ (away j hjk)).2 hj
  by_cases hda : d = a
  · exact R.no_all_equal ρ hij hik hjk hi'' hj'' (hda ▸ hk'')
  · have hcol := (R.repeated φ hij hik hjk hab hi hj hk).1
    have hcol' := (R.repeated ρ hij hik hjk (Ne.symm hda) hi'' hj'' hk'').1
    exact hdb (hcol'.symm.trans ((φ.kempeSwap_colour_of_not_reachable b d (R.edge i) (away i hik)).trans hcol))

/-- Three specified rigid edges cannot occur in a colourable physical
host satisfying the precise restoration interface. -/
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

end VacantSixTriple
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.VacantSixTriple.repeated_six_eq
#print axioms Main7A2.AuditSpecial.VacantSixTriple.impossible
