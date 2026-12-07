import Main7A2.Lean1CubicConflictLight
import Main7A2.Lean1R1LocalReceiptLight

open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.Lean1R1Physical
open Main7A2.Lean2Equality.Physical (owner_mem edge_minimal tightCubics all_loose_row)
open Main7A2.Lean1CubicPrivacy (CubicOwnerPair)
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- R124's private pair, restricted to the actual all-loose cubic
domain. The original recolouring proof is reused via the light port. -/
theorem loose_cubic_private_pair (hc : SixCritical G) {v : V}
    (hv : G.degree v=3) (hT : (row G v).card=3) :
    ∃ p q : V, p≠q ∧ p∈row G v ∧ q∈row G v ∧
      (owners G p).card=1 ∧ (owners G q).card=1 := by
  classical
  let T := row G v
  let P := T.filter (fun q => (owners G q).card=1)
  let B := T\P
  have hbad (x : V) (hx : x∈B) : ∃ z, G.Adj x z ∧ G.degree z≤4 ∧ z≠v := by
    obtain ⟨hxT,hxP⟩ := mem_sdiff.mp hx
    have ex := (G.mem_neighborFinset v x).1 (mem_filter.mp hxT).1
    have hmem : v∈owners G x := owner_mem.mpr ⟨ex.symm,Or.inl hv⟩
    have hlo := card_pos.mpr ⟨v,hmem⟩
    have hn : (owners G x).card≠1 := fun h => hxP (mem_filter.mpr ⟨hxT,h⟩)
    obtain ⟨z,hz,hzn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({v}:Finset V).card<(owners G x).card by simp; omega)
    obtain ⟨ez,hzd⟩ := owner_mem.mp hz
    exact ⟨z,ez,by omega,fun h => hzn (by simp [h])⟩
  have hB : B.card≤1 := by
    apply card_le_one.mpr
    intro x hx w hw
    by_contra hne
    have hxT := (mem_sdiff.mp hx).1
    have hwT := (mem_sdiff.mp hw).1
    obtain ⟨hxa,hx6⟩ := mem_filter.mp hxT
    obtain ⟨hwa,hw6⟩ := mem_filter.mp hwT
    have ex := ((G.mem_neighborFinset v x).1 hxa).symm
    have ew := (G.mem_neighborFinset v w).1 hwa
    obtain ⟨z,ez,hz,hzv⟩ := hbad x hx
    obtain ⟨t,et,ht,htv⟩ := hbad w hw
    have hwv : w≠v := ew.ne.symm
    let R : CubicOwnerPair G 6 x v w z t :=
      { hk := by decide
        edge := ex
        dx := hx6
        dy := hv
        dw := hw6
        dz := by omega
        dt := by omega
        hxw := hne
        hyz := hzv.symm
        hyt := htv.symm
        g := fanRoot_spoke_iff.mpr ⟨ez,hzv⟩
        f := (fanRoot_adj_of_ne ew.symm (fun h => hne h.symm) hwv).symm
        d := fanRoot_adj_of_ne et (fun h => hne h.symm) hwv }
    exact R.impossible hc.no_six_colour ((edge_minimal hc).colour_delete_edge ex)
  have hsub : P⊆T := filter_subset _ _
  have hsum := card_sdiff_add_card_eq_card hsub
  change B.card+P.card=T.card at hsum
  change T.card=3 at hT
  have hP : 2≤P.card := by omega
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<P.card by omega)
  obtain ⟨q,hq,hqn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p}:Finset V).card<P.card by simp; omega)
  exact ⟨p,q,fun h => hqn (by simp [h]),(mem_filter.mp hp).1,
    (mem_filter.mp hq).1,(mem_filter.mp hp).2,(mem_filter.mp hq).2⟩

/-- No additional local hypotheses remain in the R1 cubic payment. -/
theorem loose_cubic_receipt_fifteen (hc : SixCritical G)
    (ht : (tightCubics G).card=0) {v : V} (hv : G.degree v=3) :
    15≤receipt G v := by
  have hrow : (row G v).card=3 := all_loose_row hc ht v hv
  exact cubic_receipt_fifteen_of_private hc hv hrow (loose_cubic_private_pair hc hv hrow)

end Main7A2.Lean1R1Physical
#print axioms Main7A2.Lean1R1Physical.loose_cubic_private_pair
#print axioms Main7A2.Lean1R1Physical.loose_cubic_receipt_fifteen
