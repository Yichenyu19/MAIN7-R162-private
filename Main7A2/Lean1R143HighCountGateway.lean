import Main7A2.Lean1R143FourOwnerSaturated
import Main7A2.Lean1R143ThreeIndependentGateway

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem high_count_quartic_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    (ha : 4 ≤ (FiveVertices G).card) (hk : (degreeClass G 4).Nonempty) : False := by
  obtain ⟨hA,hσ,hL,hZ,hN,hb⟩ := high_count_quartic_profile hc hS hind ha hk
  have hP := high_count_total_private_le_one hc hS hind ha
  by_cases hQ4 : ∀ w ∈ PureOwned G, neighboursIn G (FiveVertices G) w ≤ 3
  · exact four_owner_zero_slack_no_q4_impossible hc hS hA hind hσ hL hZ hN hP hb hQ4
  · push Not at hQ4
    obtain ⟨w,hw,hs⟩ := hQ4
    exact four_owner_q4_impossible hc hS hA hind hσ hb hw (by omega)

/-- Entire original package08: at least three independent
five-owners imply minimum degree five. -/
theorem independent_high_count_min_five (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hA : 3 ≤ (FiveVertices G).card)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y) :
    ∀ v, 5 ≤ G.degree v := by
  by_cases h3 : (FiveVertices G).card=3
  · exact three_independent_min_five hc hS h3 hind
  · have h4 : 4 ≤ (FiveVertices G).card := by omega
    have hk : degreeClass G 4 = ∅ := by
      by_contra hn
      exact high_count_quartic_impossible hc hS hind h4 (nonempty_iff_ne_empty.mpr hn)
    exact high_count_no_quartic_min_five hc hS hind h4 hk

theorem independent_high_count_mixed_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hA : 3 ≤ (FiveVertices G).card)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    (hmixed : (degreeClass G 3).Nonempty ∨ (degreeClass G 4).Nonempty) : False := by
  have hmin := independent_high_count_min_five hc hS hA hind
  rcases hmixed with ⟨v,hv⟩ | ⟨v,hv⟩
  · have hd := (mem_degreeClass G v 3).1 hv
    have h := hmin v
    omega
  · have hd := (mem_degreeClass G v 4).1 hv
    have h := hmin v
    omega

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.independent_high_count_min_five
#print axioms Main7A2.Lean1R143.independent_high_count_mixed_impossible
