import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Lean.Elab.Tactic.Omega

open Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

namespace Main7A2.Lean1R1Physical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def layer (d : Nat) : Finset V := univ.filter (fun v => G.degree v=d)
def row (a : V) : Finset V := (G.neighborFinset a).filter (fun q => G.degree q=6)
def owners (q : V) : Finset V :=
  ((layer G 3).filter (G.Adj q)) ∪ ((layer G 4).filter (G.Adj q))
def receipt (a : V) : Nat := ∑ q∈row G a, 6/(owners G q).card
def clean : Finset V := (layer G 6).filter (fun q => ∀ a, G.Adj q a → 5≤G.degree a)

private theorem row_eq (a : V) : row G a=(layer G 6).filter (G.Adj a) := by
  ext q
  simp [row,layer,SimpleGraph.mem_neighborFinset,and_comm]

private theorem low_disjoint : Disjoint (layer G 3) (layer G 4) := by
  apply disjoint_left.mpr
  intro a ha hb
  have h3 := (mem_filter.mp ha).2
  have h4 := (mem_filter.mp hb).2
  omega

/-- Exact mixed-owner conservation on the actual graph, including both
degree-three and degree-four owners. No criticality or old finite
certificate chain is needed for this identity. -/
theorem receipt_sum_exchange :
    (∑ a∈layer G 3, receipt G a)+(∑ a∈layer G 4, receipt G a) =
      ∑ q∈layer G 6, (owners G q).card * (6/(owners G q).card) := by
  classical
  let L := layer G 3 ∪ layer G 4
  let Q := layer G 6
  have howners (q : V) : L.filter (fun a => G.Adj a q)=owners G q := by
    ext a
    simp only [L,owners,mem_filter,mem_union]
    constructor
    · rintro ⟨h,he⟩
      rcases h with h|h
      · exact Or.inl ⟨h,he.symm⟩
      · exact Or.inr ⟨h,he.symm⟩
    · rintro (⟨h,he⟩|⟨h,he⟩)
      · exact ⟨Or.inl h,he.symm⟩
      · exact ⟨Or.inr h,he.symm⟩
  rw [←sum_union (low_disjoint G)]
  change (∑ a∈L, receipt G a)=_
  unfold receipt
  calc
    (∑ a∈L,∑ q∈row G a,6/(owners G q).card) =
        ∑ a∈L,∑ q∈Q,if G.Adj a q then 6/(owners G q).card else 0 := by
          apply sum_congr rfl
          intro a _
          rw [row_eq G a,sum_filter]
    _ = ∑ q∈Q,∑ a∈L,if G.Adj a q then 6/(owners G q).card else 0 := by rw [sum_comm]
    _ = ∑ q∈Q,∑ a∈owners G q,6/(owners G q).card := by
          apply sum_congr rfl
          intro q _
          rw [←sum_filter,howners q]
    _ = _ := by
          apply sum_congr rfl
          intro q _
          simp [nsmul_eq_mul]

/-- If no vertex has degree below three, the unused six-vertices are
precisely the clean full vertices. -/
theorem clean_iff_zero_owners (hmin : ∀ v, 3≤G.degree v)
    {q : V} (hq : q∈layer G 6) :
    q∈clean G ↔ (owners G q).card=0 := by
  constructor
  · intro hc
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    rcases mem_union.mp ha with ha|ha
    · have hd := (mem_filter.mp (mem_filter.mp ha).1).2
      have h := (mem_filter.mp hc).2 a (mem_filter.mp ha).2
      omega
    · have hd := (mem_filter.mp (mem_filter.mp ha).1).2
      have h := (mem_filter.mp hc).2 a (mem_filter.mp ha).2
      omega
  · intro hz
    refine mem_filter.mpr ⟨hq,?_⟩
    intro a e
    by_contra hn
    have h := hmin a
    have hd : G.degree a=3 ∨ G.degree a=4 := by omega
    have ha : a∈owners G q := by
      rcases hd with hd|hd
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,e⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,e⟩)
    have hp := card_pos.mpr ⟨a,ha⟩
    omega

/-- Clean-adjusted R1 conservation on actual finite simple graphs.
All payments are in sixths of a unit. -/
theorem clean_adjusted_conservation (hmin : ∀ v, 3≤G.degree v) :
    (∑ a∈layer G 3,receipt G a)+(∑ a∈layer G 4,receipt G a)
      ≤ 6*((layer G 6).card-(clean G).card) := by
  classical
  let Q := layer G 6
  let C := clean G
  have hactive : Q.filter (fun q => (owners G q).card≠0)=Q\C := by
    ext q
    simp only [mem_filter,mem_sdiff]
    constructor
    · rintro ⟨hq,hn⟩
      exact ⟨hq,fun hc => hn ((clean_iff_zero_owners G hmin hq).1 hc)⟩
    · rintro ⟨hq,hn⟩
      exact ⟨hq,fun hz => hn ((clean_iff_zero_owners G hmin hq).2 hz)⟩
  have hpoint (q : V) :
      (owners G q).card*(6/(owners G q).card)≤
        if (owners G q).card≠0 then 6 else 0 := by
    by_cases hz : (owners G q).card=0
    · simp [hz]
    · simp only [hz,ne_eq,not_false_eq_true,if_true]
      simpa [Nat.mul_comm] using Nat.div_mul_le_self 6 (owners G q).card
  rw [receipt_sum_exchange]
  calc
    _ ≤ ∑ q∈Q,if (owners G q).card≠0 then 6 else 0 :=
      sum_le_sum (fun q _ => hpoint q)
    _ = 6*(Q.filter (fun q => (owners G q).card≠0)).card := by
      rw [←sum_filter]
      simp [nsmul_eq_mul,mul_comm]
    _ = _ := by rw [hactive,card_sdiff_of_subset (show C⊆Q from filter_subset _ _)]

/-- R1 lower receipts plus the bad density degree-population inequality
imply the required charge bound. Extra half-units from two-full quartics
may be retained separately. -/
theorem all_loose_charge_with_bonus (hmin : ∀ v, 3≤G.degree v)
    (h3 : ∀ a∈layer G 3, 15≤receipt G a)
    (h4 : ∀ a∈layer G 4, 9≤receipt G a)
    (hbad : (layer G 6).card≤2*(layer G 3).card+(layer G 4).card+2) :
    (layer G 3).card+(layer G 4).card+2*(clean G).card≤4 := by
  have h3sum : 15*(layer G 3).card ≤ ∑ a∈layer G 3, receipt G a := by
    simpa [mul_comm] using (sum_le_sum (s:=layer G 3) h3)
  have h4sum : 9*(layer G 4).card ≤ ∑ a∈layer G 4, receipt G a := by
    simpa [mul_comm] using (sum_le_sum (s:=layer G 4) h4)
  have hcons := clean_adjusted_conservation G hmin
  have hc : (clean G).card≤(layer G 6).card := card_le_card (filter_subset _ _)
  omega

end Main7A2.Lean1R1Physical
#print axioms Main7A2.Lean1R1Physical.receipt_sum_exchange
#print axioms Main7A2.Lean1R1Physical.clean_iff_zero_owners
#print axioms Main7A2.Lean1R1Physical.clean_adjusted_conservation
#print axioms Main7A2.Lean1R1Physical.all_loose_charge_with_bonus
