import Main7A2.AuditR82R66IntegerSupport
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.SixSupport
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

theorem no_full_crossing (hC : Capacity H) {U : Finset V}
    (hzero : cutPayment H 5 U = 0) {v w : V}
    (hv : v ∈ Q H) (hvu : v ∉ U) (hw : w ∈ Q H) (hwu : w ∈ U) :
    ¬ H.Adj v w := by
  classical
  intro e
  let A := U ∩ Q H
  let B := Q H \ U
  have hvB : v ∈ B := mem_sdiff.mpr ⟨hv,hvu⟩
  have hwA : w ∈ A := mem_inter.mpr ⟨hwu,hw⟩
  have hn : 1 ≤ neighboursIn H A v := by
    rw [r35c_neighboursIn_card]
    have h := card_pos.mpr (show (A.filter (H.Adj v)).Nonempty from ⟨w,mem_filter.mpr ⟨hwA,e⟩⟩)
    omega
  have hb : neighboursIn H A v ≤ edgesBetween H B A :=
    single_le_sum (fun u _ => nin_nonneg H A u) hvB
  have h := cut_full_boundary H hC U
  change edgesBetween H B A ≤ cutPayment H 5 U at h
  omega

/-- A connected full core cannot be split across a zero-payment
cut, provided at least one full vertex survives. -/
theorem full_core_survives (hC : Capacity H)
    (hconn : (H.induce (↑(Q H) : Set V)).Connected)
    {U : Finset V} (hzero : cutPayment H 5 U = 0)
    (hkeep : ∃ v ∈ Q H, v ∉ U) : Disjoint U (Q H) := by
  classical
  obtain ⟨v,hv,hvu⟩ := hkeep
  apply disjoint_left.mpr
  intro w hwu hw
  let K := H.induce (↑(Q H) : Set V)
  let a : ↥(↑(Q H) : Set V) := ⟨v,hv⟩
  let b : ↥(↑(Q H) : Set V) := ⟨w,hw⟩
  have reach : K.Reachable a b := hconn.preconnected a b
  have closed {z : ↥(↑(Q H) : Set V)} (h : Relation.ReflTransGen K.Adj a z) :
      (z:V) ∉ U := by
    induction h with
    | refl => exact hvu
    | tail _ e ih =>
      intro hzu
      exact no_full_crossing H hC hzero (by exact Subtype.property _) ih (by exact Subtype.property _) hzu e
  exact closed ((K.reachable_iff_reflTransGen a b).1 reach) hwu

/-- The equality clause of R66 N.1. A subgraph with excess
at least three must contain every host vertex and every host edge.
The density premise is an explicit integer inequality, not an axiom. -/
theorem stability (hC : Capacity H)
    (hconn : (H.induce (↑(Q H) : Set V)).Connected)
    (hstrict : ∀ v ∉ Q H, 5-(H.degree v:ℤ) < neighboursIn H (Q H) v)
    (hEx : 2*edgeCount H-5*vertexCount (V := V) ≤ 3)
    (U : Finset V) (hkeep : ∃ v ∈ Q H, v ∈ U)
    (E : Finset (Sym2 (↥(↑U : Set V))))
    (hE : E ⊆ (H.induce (↑U : Set V)).edgeFinset)
    (hLMZ : 3 ≤ 2*(E.card:ℤ)-5*(U.card:ℤ)) :
    U = univ ∧ E = (H.induce (↑U : Set V)).edgeFinset := by
  classical
  let W := univ \ U
  have hW : univ \ W = U := by ext v; simp [W]
  have hcut := inducedExcess_sdiff H 5 W
  rw [hW,inducedExcess_eq_twice_edges_sub,RoutedCharge.r51c_univ_excess] at hcut
  have hcard := card_le_card hE
  have hnon := cut_nonneg H hC W
  have hz : cutPayment H 5 W = 0 := by omega
  have hkeep' : ∃ v ∈ Q H, v ∉ W := by
    obtain ⟨v,hv,hu⟩ := hkeep
    exact ⟨v,hv,fun hw => (mem_sdiff.mp hw).2 hu⟩
  have hdis := full_core_survives H hC hconn hz hkeep'
  have hWe : W = ∅ := by
    by_contra hn
    have hne : W.Nonempty := nonempty_iff_ne_empty.mpr hn
    have hp := strict_cut H W hdis hstrict hne
    omega
  have hU : U = univ := by rw [← hW,hWe]; simp
  have hc : (H.induce (↑U : Set V)).edgeFinset.card ≤ E.card := by omega
  exact ⟨hU,eq_of_subset_of_card_le hE hc⟩

/-- The strict-density half of N.1, with the external LMZ
numerical conclusion isolated as an explicit premise. -/
theorem below_three_no_dense_subgraph (hC : Capacity H)
    (hEx : 2*edgeCount H-5*vertexCount (V := V) < 3)
    (U : Finset V) (E : Finset (Sym2 (↥(↑U : Set V))))
    (hE : E ⊆ (H.induce (↑U : Set V)).edgeFinset)
    (hLMZ : 3 ≤ 2*(E.card:ℤ)-5*(U.card:ℤ)) : False := by
  have h := subgraph_excess_le H hC U E hE
  omega

end Main7A2.SixSupport
#print axioms Main7A2.SixSupport.no_full_crossing
#print axioms Main7A2.SixSupport.full_core_survives
#print axioms Main7A2.SixSupport.stability
#print axioms Main7A2.SixSupport.below_three_no_dense_subgraph
