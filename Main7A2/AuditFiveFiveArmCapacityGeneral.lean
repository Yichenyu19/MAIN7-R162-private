import Main7A2.AuditFiveFivePairLockGeneral
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V}

structure FiveFiveArm (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (c : Fin 7) (w z : V) where
  hxw : x ≠ w
  hxz : x ≠ z
  hyz : y ≠ z
  low : G.degree z ≤ 5
  stem : (FanRoot G x y).Adj y w
  leg : (FanRoot G x y).Adj w z
  retained : φ.colour stem ≠ c

namespace FiveFiveRoot
variable (R : FiveFiveRoot G x y)
include R

theorem arm_missing_card (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c : Fin 7} {w z : V} (A : FiveFiveArm φ c w z) :
    G.degree z + (φ.retainedMissing univ z).card = 7 := by
  have h := φ.degree_add_fanMissing R.edge z
  simpa only [A.hxz.symm,A.hyz.symm,or_self,ite_false,Nat.add_zero] using h

theorem arm_missing_subset (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c : Fin 7} (hcR : c ∈ commonPresent φ) {w z : V} (A : FiveFiveArm φ c w z) :
    φ.retainedMissing univ z ⊆ (univ : Finset (Fin 7)).erase c := by
  intro m hm
  have hleg := R.retained_leg hc A.hxw A.hxz A.hyz A.low φ hcR A.stem A.leg A.retained
  exact mem_erase.mpr ⟨fun h => (mem_filter.mp hm).2 A.leg.symm
    ((φ.symmetric A.leg.symm).trans (hleg.trans h.symm)),mem_univ _⟩

theorem arm_missing_disjoint (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c : Fin 7} (hcR : c ∈ commonPresent φ) {w u z t : V}
    (A : FiveFiveArm φ c w z) (B : FiveFiveArm φ c u t) (hwu : w ≠ u) :
    Disjoint (φ.retainedMissing univ z) (φ.retainedMissing univ t) := by
  classical
  have hzt : z ≠ t := by
    intro h
    subst t
    have ha := R.retained_leg hc A.hxw A.hxz A.hyz A.low φ hcR A.stem A.leg A.retained
    have hb := R.retained_leg hc B.hxw B.hxz B.hyz B.low φ hcR B.stem B.leg B.retained
    exact φ.proper A.leg.symm B.leg.symm hwu
      ((φ.symmetric A.leg.symm).trans (ha.trans (hb.symm.trans (φ.symmetric B.leg.symm).symm)))
  apply disjoint_left.mpr
  intro m hm hn
  exact R.retained_pair_no_shared_missing hc A.hxw B.hxw A.hxz B.hxz A.hyz B.hyz hzt
    A.low B.low φ hcR A.stem A.leg B.stem B.leg A.retained B.retained
    (mem_filter.mp hm).2 (mem_filter.mp hn).2

theorem arm_pair_degree_sum (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c : Fin 7} (hcR : c ∈ commonPresent φ) {w u z t : V}
    (A : FiveFiveArm φ c w z) (B : FiveFiveArm φ c u t) (hwu : w ≠ u) :
    8 ≤ G.degree z + G.degree t := by
  classical
  have hsub := union_subset (R.arm_missing_subset hc φ hcR A)
    (R.arm_missing_subset hc φ hcR B)
  have h := card_le_card hsub
  rw [card_union_of_disjoint (R.arm_missing_disjoint hc φ hcR A B hwu),
    card_erase_of_mem (mem_univ c),card_univ,Fintype.card_fin] at h
  have ha := R.arm_missing_card φ A
  have hb := R.arm_missing_card φ B
  omega

/-- Three retained low arms with distinct stems exhaust six
vacancies; none of their remote endpoints can have degree below five. -/
theorem arm_triple_degree_sum (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c : Fin 7} (hcR : c ∈ commonPresent φ) {w u v z t r : V}
    (A : FiveFiveArm φ c w z) (B : FiveFiveArm φ c u t) (D : FiveFiveArm φ c v r)
    (hwu : w ≠ u) (hwv : w ≠ v) (huv : u ≠ v) :
    15 ≤ G.degree z + G.degree t + G.degree r := by
  classical
  have hd := disjoint_union_left.mpr ⟨R.arm_missing_disjoint hc φ hcR A D hwv,
    R.arm_missing_disjoint hc φ hcR B D huv⟩
  have hsub := union_subset (union_subset (R.arm_missing_subset hc φ hcR A)
    (R.arm_missing_subset hc φ hcR B)) (R.arm_missing_subset hc φ hcR D)
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd,card_union_of_disjoint (R.arm_missing_disjoint hc φ hcR A B hwu),
    card_erase_of_mem (mem_univ c),card_univ,Fintype.card_fin] at h
  have ha := R.arm_missing_card φ A
  have hb := R.arm_missing_card φ B
  have hd' := R.arm_missing_card φ D
  omega

end FiveFiveRoot
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.arm_missing_card
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.arm_missing_subset
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.arm_missing_disjoint
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.arm_pair_degree_sum
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.arm_triple_degree_sum
