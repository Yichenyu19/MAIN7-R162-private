import Main7A2.AuditR74MarkedSixRigid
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
structure RigidTriple (H : SimpleGraph V) where
  support : Fin 3 → V
  tip : Fin 3 → V
  inj : Function.Injective support
  tip_away : ∀ i j, tip i ≠ support j
  edge : ∀ i, H.Adj (support i) (tip i)
  missing_support : ∀ (φ : ProperEdgeColouring H 7) i,
    ∃ m, ∀ d, φ.Missing (support i) d ↔ d = m
  missing_tip : ∀ (φ : ProperEdgeColouring H 7) i,
    ∃ m, ∀ d, φ.Missing (tip i) d ↔ d = m
  no_distinct : ∀ (φ : ProperEdgeColouring H 7) {i j k : Fin 3},
    i ≠ j → i ≠ k → j ≠ k → ∀ {a b c : Fin 7},
    φ.Missing (support i) a → φ.Missing (support j) b →
    φ.Missing (support k) c → a ≠ b → a ≠ c → b ≠ c → False
  repeated : ∀ (φ : ProperEdgeColouring H 7) {i j k : Fin 3},
    i ≠ j → i ≠ k → j ≠ k → ∀ {a b : Fin 7},
    a ≠ b → φ.Missing (support i) a → φ.Missing (support j) a →
    φ.Missing (support k) b →
    φ.colour (edge i) = b ∧ φ.colour (edge j) = b

namespace RigidTriple
variable (R : RigidTriple H)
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

/-- In every two-plus-one pattern the singleton's specified edge
must use the repeated missing colour. -/
theorem singleton_edge (φ : ProperEdgeColouring H 7) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {a b : Fin 7}
    (hab : a ≠ b) (hi : φ.Missing (R.support i) a)
    (hj : φ.Missing (R.support j) a) (hk : φ.Missing (R.support k) b) :
    φ.colour (R.edge k) = a := by
  classical
  let ψ := φ.kempeSwap a b (R.support k)
  have hk' : ψ.Missing (R.support k) a := swap_missing_rev SimpleGraph.Reachable.rfl hk
  have changeK : ψ.colour (R.edge k) = Equiv.swap a b (φ.colour (R.edge k)) :=
    φ.kempeSwap_colour_of_reachable a b (R.edge k) SimpleGraph.Reachable.rfl
  have finish (h : ψ.colour (R.edge k) = b) : φ.colour (R.edge k) = a := by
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
    exact finish (R.repeated ψ hjk hij.symm hik.symm hab hj' hk' hi').2
  · have hi' := (φ.missing_kempeSwap_of_not_reachable a b a _ _ hri).2 hi
    by_cases hrj : (φ.twoColour a b).Reachable (R.support k) (R.support j)
    · have hj' : ψ.Missing (R.support j) b := swap_missing hrj hj
      exact finish (R.repeated ψ hik hij hjk.symm hab hi' hk' hj').2
    · have hj' := (φ.missing_kempeSwap_of_not_reachable a b a _ _ hrj).2 hj
      exact False.elim (R.no_all_equal ψ hij hik hjk hi' hj' hk')

/-- No two-plus-one pattern can coexist with three specified rigid
edges. This uses only complete physical Kempe components. -/
theorem no_two_plus_one (φ : ProperEdgeColouring H 7) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {a b : Fin 7}
    (hab : a ≠ b) (hi : φ.Missing (R.support i) a)
    (hj : φ.Missing (R.support j) a) (hk : φ.Missing (R.support k) b) : False := by
  classical
  have hcol := R.singleton_edge φ hij hik hjk hab hi hj hk
  have tipA : ¬ φ.Missing (R.tip k) a := fun h => h (R.edge k).symm
    ((φ.symmetric (R.edge k).symm).trans hcol)
  have tipD (d : Fin 7) (hda : d ≠ a) (hdb : d ≠ b) :
      ¬ φ.Missing (R.tip k) d := by
    intro hd
    let ψ := φ.kempeSwap a d (R.support i)
    have hi' : ψ.Missing (R.support i) d := swap_missing SimpleGraph.Reachable.rfl hi
    have hk' : ψ.Missing (R.support k) b :=
      (AuditReceiver.kempe_missing_fixed_iff φ a d b (R.support i) (R.support k) hab.symm hdb.symm).2 hk
    have hrj : (φ.twoColour a d).Reachable (R.support i) (R.support j) := by
      by_contra hn
      have hj' := (φ.missing_kempeSwap_of_not_reachable a d a _ _ hn).2 hj
      exact R.no_distinct ψ hij hik hjk hi' hj' hk' hda hdb hab
    have hj' : ψ.Missing (R.support j) d := swap_missing hrj hj
    have hnew := R.singleton_edge ψ hij hik hjk hdb hi' hj' hk'
    have hrk : (φ.twoColour a d).Reachable (R.support i) (R.support k) := by
      by_contra hn
      have he := φ.kempeSwap_colour_of_not_reachable a d (R.edge k) hn
      exact hda (hnew.symm.trans (he.trans hcol))
    have hrT : (φ.twoColour a d).Reachable (R.support i) (R.tip k) :=
      hrk.trans (show (φ.twoColour a d).Adj (R.support k) (R.tip k) from
        ⟨R.edge k,.inl hcol⟩).reachable
    exact φ.three_kempe_ends_separate (R.inj.ne hij) (R.tip_away k i).symm (R.tip_away k j).symm
      (endpoint_of_missing_present φ hi (R.unique_present hi hda.symm))
      (endpoint_of_missing_present φ hj (R.unique_present hj hda.symm))
      (endpoint_of_present_missing φ tipA hd) hrj hrT
  obtain ⟨m,hm⟩ := R.missing_tip φ k
  have hmb : m = b := by
    by_contra hn
    have hma : m ≠ a := fun h => tipA ((hm a).2 h.symm)
    exact tipD m hma hn ((hm m).2 rfl)
  have htb : φ.Missing (R.tip k) b := (hm b).2 hmb.symm
  let ψ := φ.kempeSwap a b (R.support k)
  have hlink : (φ.twoColour a b).Reachable (R.support k) (R.tip k) :=
    (show (φ.twoColour a b).Adj (R.support k) (R.tip k) from ⟨R.edge k,.inl hcol⟩).reachable
  have hri : ¬ (φ.twoColour a b).Reachable (R.support k) (R.support i) :=
    φ.three_kempe_ends_separate (R.tip_away k k).symm (R.inj.ne hik.symm) (R.tip_away k i)
      (endpoint_of_present_missing φ (R.unique_present hk hab.symm) hk)
      (endpoint_of_present_missing φ tipA htb)
      (endpoint_of_missing_present φ hi (R.unique_present hi hab)) hlink
  have hrj : ¬ (φ.twoColour a b).Reachable (R.support k) (R.support j) :=
    φ.three_kempe_ends_separate (R.tip_away k k).symm (R.inj.ne hjk.symm) (R.tip_away k j)
      (endpoint_of_present_missing φ (R.unique_present hk hab.symm) hk)
      (endpoint_of_present_missing φ tipA htb)
      (endpoint_of_missing_present φ hj (R.unique_present hj hab)) hlink
  exact R.no_all_equal ψ hij hik hjk
    ((φ.missing_kempeSwap_of_not_reachable a b a _ _ hri).2 hi)
    ((φ.missing_kempeSwap_of_not_reachable a b a _ _ hrj).2 hj)
    (swap_missing_rev SimpleGraph.Reachable.rfl hk)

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

end RigidTriple
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.RigidTriple.no_all_equal
#print axioms Main7A2.AuditSpecial.RigidTriple.singleton_edge
#print axioms Main7A2.AuditSpecial.RigidTriple.no_two_plus_one
#print axioms Main7A2.AuditSpecial.RigidTriple.impossible
