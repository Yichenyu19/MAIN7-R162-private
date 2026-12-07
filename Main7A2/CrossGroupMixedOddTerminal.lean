import Main7.Basic
open Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.CrossGroupMixed
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- R92 full-high odd terminal: two private full neighbours per cubic
and four distinct full neighbours of the quartic require at least
2*k+4 rows. The graph-theoretic privacy hypothesis is explicit. -/
theorem private_row_budget (A Q : Finset V) (x : V)
    (hx : H.degree x=4) (hA : ∀ v∈A, H.degree v=3)
    (hD : (Q.filter (H.Adj x)).card=4)
    (hprivate : ∀ v∈A, ∃ P : Finset V, P⊆Q ∧ P.card=2 ∧
      ∀ q∈P, H.Adj v q ∧
        ∀ w, H.degree w≤4 → H.Adj q w → w=v) :
    2*A.card+4≤Q.card := by
  classical
  let P (v : V) : Finset V := if hv : v∈A then (hprivate v hv).choose else ∅
  have hp (v : V) (hv : v∈A) : P v⊆Q ∧ (P v).card=2 ∧
      ∀ q∈P v, H.Adj v q ∧
        ∀ w, H.degree w≤4 → H.Adj q w → w=v := by
    simpa only [P,dif_pos hv] using (hprivate v hv).choose_spec
  have hpair : (↑A : Set V).PairwiseDisjoint P := by
    intro v hv w hw hne
    apply disjoint_left.mpr
    intro q hq hq'
    have he := ((hp v hv).2.2 q hq).2 w (by have := hA w hw; omega)
      ((hp w hw).2.2 q hq').1.symm
    exact hne he.symm
  let B := A.biUnion P
  let D := Q.filter (H.Adj x)
  have hBsub : B⊆Q := by
    intro q hq
    obtain ⟨v,hv,hqv⟩ := mem_biUnion.mp hq
    exact (hp v hv).1 hqv
  have hBd : B.card=2*A.card := by
    change (A.biUnion P).card=2*A.card
    rw [card_biUnion hpair]
    calc
      _ = ∑ _v ∈ A,(2:ℕ) := sum_congr rfl (fun v hv => (hp v hv).2.1)
      _ = _ := by simp [mul_comm]
  have hdis : Disjoint B D := by
    apply disjoint_left.mpr
    intro q hq hd
    obtain ⟨v,hv,hqv⟩ := mem_biUnion.mp hq
    have he := ((hp v hv).2.2 q hqv).2 x (by omega) (mem_filter.mp hd).2.symm
    have h := hA v hv
    rw [← he] at h
    omega
  have hsub : B∪D⊆Q := union_subset hBsub (filter_subset _ _)
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdis,hBd] at hcard
  change D.card=4 at hD
  omega

theorem full_high_odd_terminal (A Q : Finset V) (x : V)
    (hx : H.degree x=4) (hA : ∀ v∈A, H.degree v=3)
    (hQ : Q.card=2*A.card+3)
    (hD : (Q.filter (H.Adj x)).card=4)
    (hprivate : ∀ v∈A, ∃ P : Finset V, P⊆Q ∧ P.card=2 ∧
      ∀ q∈P, H.Adj v q ∧
        ∀ w, H.degree w≤4 → H.Adj q w → w=v) : False := by
  have h := private_row_budget H A Q x hx hA hD hprivate
  omega
end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.private_row_budget
#print axioms Main7A2.CrossGroupMixed.full_high_odd_terminal
