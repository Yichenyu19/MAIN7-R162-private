import Main7A2.AuditR59TwoSixGoodClosure

open Finset Main7
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- CLMZ Lemma 2.12(2), in the exact local form needed by the
three-independent-five-owner branch: a double-six owner with
exactly three full supports cannot have two triple supports. -/
theorem no_double_six_two_triple_supports
    (hc : SevenCritical G)
    {x y s : V} (R : TwoSixPaymentRoot G x y s)
    (hF : (fullNeighbours G y).card = 3)
    {u v : V}
    (hu : u ∈ fullNeighbours G y) (hv : v ∈ fullNeighbours G y)
    (huv : u ≠ v)
    (hu3 : 3 ≤ (lowHits G u).card) (hv3 : 3 ≤ (lowHits G v).card) :
    False := by
  classical
  have hsmall := five_two_six_two_small hc R
  have hUV : ({u,v}:Finset V) ⊆ fullNeighbours G y := by
    intro w hw
    rcases mem_insert.mp hw with hw | hw
    · subst w
      exact hu
    · rw [mem_singleton] at hw
      subst w
      exact hv
  have hdiff : (fullNeighbours G y \ {u,v}).card = 1 := by
    rw [card_sdiff_of_subset hUV,card_pair huv]
    omega
  have hsub : SmallFiveSupports G y ⊆ fullNeighbours G y \ {u,v} := by
    intro w hw
    have hwF := (mem_filter.mp hw).1
    have hwSmall := (mem_filter.mp hw).2
    have hwu : w ≠ u := by
      intro h
      subst w
      have hh := hwSmall
      omega
    have hwv : w ≠ v := by
      intro h
      subst w
      have hh := hwSmall
      omega
    exact mem_sdiff.mpr ⟨hwF,by simp [hwu,hwv]⟩
  have hle : (SmallFiveSupports G y).card ≤ 1 := by
    calc
      (SmallFiveSupports G y).card ≤ (fullNeighbours G y \ {u,v}).card :=
        card_le_card hsub
      _ = 1 := hdiff
  omega

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.no_double_six_two_triple_supports

