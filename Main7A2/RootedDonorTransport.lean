import Main7A2.RigidDonorLocal
open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def rerootLegs {x a b u : V} (U : TerminalLegs (FanRoot G x a) u)
    (hux : u ≠ x) (hua : u ≠ a) (hub : u ≠ b) :
    TerminalLegs (FanRoot G x b) u where
  first := U.first
  second := U.second
  e₁ := fanRoot_adj_of_ne (fanRoot_adj_iff.mp U.e₁).1 hux hub
  e₂ := fanRoot_adj_of_ne (fanRoot_adj_iff.mp U.e₂).1 hux hub
  distinct := U.distinct
  exhaustive w e := U.exhaustive w
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp e).1 hux hua)

namespace DonorPairs
variable {I : Type*} [Fintype I] {d : V} (A : DonorPairs G d I)

/-- Move the actual colour table to the donor's stored root, preserving
all selected nonroot leg colours and missing sets. -/
theorem cross_at_any_root (hc : SevenCritical G) (cross : A.RootCross)
    {r i j : I} (hir : i ≠ r) (hjr : j ≠ r) (hij : i ≠ j)
    {a : V} (ha : G.Adj (A.terminal r) a)
    (U : TerminalLegs (FanRoot G (A.terminal r) a) (A.terminal i))
    (W : TerminalLegs (FanRoot G (A.terminal r) a) (A.terminal j))
    (hU : G.Adj d U.first) (hW : G.Adj d W.first) :
    CrossRule U W := by
  intro φ hi hj
  obtain ⟨ψ,hm⟩ := degree_two_root_move_any hc (A.degree_two r) ha (A.legs r).e₁ φ
  have hix : A.terminal i ≠ A.terminal r := fun e => hir (A.injective e)
  have hjx : A.terminal j ≠ A.terminal r := fun e => hjr (A.injective e)
  have hia := A.terminal_ne_parent hc i r ha
  have hja := A.terminal_ne_parent hc j r ha
  have hib := A.terminal_ne_parent hc i r (A.legs r).e₁
  have hjb := A.terminal_ne_parent hc j r (A.legs r).e₁
  let U' := rerootLegs U hix hia hib
  let W' := rerootLegs W hjx hja hjb
  have hselU : U'.selected ψ = U.selected φ := hm.colour_kept U.e₁ U'.e₁
  have hselW : W'.selected ψ = W.selected φ := hm.colour_kept W.e₁ W'.e₁
  apply cross r i j hir hjr hij U' W' hU hW ψ
  · rw [hselU]
    exact (root_move_missing_iff hm hjx hja hjb _).1 hi
  · rw [hselW]
    exact (root_move_missing_iff hm hix hia hib _).1 hj

theorem kite_at_any_root (hc : SevenCritical G) (kite : A.RootKite)
    {r i j : I} (hr : A.Double r)
    (hir : i ≠ r) (hjr : j ≠ r) (hij : i ≠ j)
    {a : V} (ha : G.Adj (A.terminal r) a)
    (U : TerminalLegs (FanRoot G (A.terminal r) a) (A.terminal i))
    (W : TerminalLegs (FanRoot G (A.terminal r) a) (A.terminal j))
    (hU : G.Adj d U.first) (hW : G.Adj d W.first) :
    DoubleRootRule U W := by
  intro φ he hsame
  obtain ⟨ψ,hm⟩ := degree_two_root_move_any hc (A.degree_two r) ha (A.legs r).e₁ φ
  have hix : A.terminal i ≠ A.terminal r := fun e => hir (A.injective e)
  have hjx : A.terminal j ≠ A.terminal r := fun e => hjr (A.injective e)
  have hia := A.terminal_ne_parent hc i r ha
  have hja := A.terminal_ne_parent hc j r ha
  have hib := A.terminal_ne_parent hc i r (A.legs r).e₁
  have hjb := A.terminal_ne_parent hc j r (A.legs r).e₁
  let U' := rerootLegs U hix hia hib
  let W' := rerootLegs W hjx hja hjb
  have hselU : U'.selected ψ = U.selected φ := hm.colour_kept U.e₁ U'.e₁
  have hselW : W'.selected ψ = W.selected φ := hm.colour_kept W.e₁ W'.e₁
  apply kite r i j hr hir hjr hij U' W' hU hW ψ
  · exact hselU.trans (he.trans hselW.symm)
  · intro q
    exact (root_move_missing_iff hm hix hia hib q).symm.trans
      ((hsame q).trans (root_move_missing_iff hm hjx hja hjb q))

end DonorPairs
end Main7A2
