import Main7.IntegerCut

open Finset
open scoped BigOperators

namespace Main7A2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The net charge after an antisymmetric integer transfer.
A positive value of `flow v w` is a unit sent from `v` to `w`. -/
def finalCharge (k : ℤ) (flow : V → V → ℤ) (v : V) : ℤ :=
  (G.degree v : ℤ) - k - ∑ w : V, flow v w

/-- Internal transfers cancel exactly, not merely up to an inequality. -/
theorem sum_antisymmetric_flow_eq_zero (flow : V → V → ℤ)
    (anti : ∀ v w, flow v w = -flow w v) :
    (∑ v : V, ∑ w : V, flow v w) = 0 := by
  have hneg : (∑ v : V, ∑ w : V, flow v w) =
      -(∑ v : V, ∑ w : V, flow v w) := by
    calc
      (∑ v : V, ∑ w : V, flow v w) =
          ∑ w : V, ∑ v : V, flow v w := Finset.sum_comm
      _ = ∑ w : V, ∑ v : V, -flow w v := by
        apply Finset.sum_congr rfl
        intro w _
        apply Finset.sum_congr rfl
        intro v _
        exact anti v w
      _ = -(∑ w : V, ∑ v : V, flow w v) := by
        simp only [Finset.sum_neg_distrib]
      _ = -(∑ v : V, ∑ w : V, flow v w) := by
        rw [Finset.sum_comm]
  omega

/-- The total charge is unchanged by any antisymmetric transfer system. -/
theorem totalCharge_eq_initialDefect (k : ℤ) (flow : V → V → ℤ)
    (anti : ∀ v w, flow v w = -flow w v) :
    (∑ v : V, finalCharge G k flow v) =
      Main7.inducedExcess G k Finset.univ := by
  unfold finalCharge Main7.inducedExcess
  simp only [Main7.neighboursIn_univ]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hflow := sum_antisymmetric_flow_eq_zero (V := V) flow anti
  simp [hflow]

/-- Summing the degree charges gives the exact graph excess
`2 |E(G)| - k |V(G)|`. This is the common arithmetic interface
for both the CLMZ discharging and the six-payment argument. -/
theorem totalCharge_eq_edgeExcess (k : ℤ) (flow : V → V → ℤ)
    (anti : ∀ v w, flow v w = -flow w v) :
    (∑ v : V, finalCharge G k flow v) =
      2 * Main7.edgeCount G - k * Main7.vertexCount (V := V) := by
  rw [totalCharge_eq_initialDefect G k flow anti]
  unfold Main7.inducedExcess Main7.edgeCount Main7.vertexCount
  simp only [Main7.neighboursIn_univ, Finset.sum_sub_distrib]
  have hsum : (∑ v : V, (G.degree v : ℤ)) =
      (2 * G.edgeFinset.card : ℤ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hsum]
  simp [mul_comm]

end Main7A2
