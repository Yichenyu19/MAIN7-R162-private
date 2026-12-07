import Main7A2.Lean1R143IndependentQ0Terminal
import Main7A2.Lean1R143ThreeOwnerTripleUniform

open Finset Main7 Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Unified three-independent-owner reduction. No numeric profile
is passed in by the caller. The q>=3 branch returns to min-degree five. -/
theorem three_independent_min_five (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hA : (FiveVertices G).card = 3)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y) :
    ∀ v, 5 ≤ G.degree v := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (FiveVertices G).card by omega)
  let q := (MidFiveSlots G x).card
  have hq (y : V) (hy : y ∈ FiveVertices G) :
      (MidFiveSlots G y).card = q := by
    change (MidFiveSlots G y).card = (MidFiveSlots G x).card
    rw [three_owner_mid_uniform hc hS hA hy hx]
  have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · exact False.elim (q0_three_independent_impossible hc hS hA hind
      (fun y hy => (hq y hy).trans h0))
  · exact False.elim (q1_three_independent_impossible hc hS hA hind
      (fun y hy => (hq y hy).trans h1))
  · exact False.elim (q2_three_independent_impossible hc hS hA hind
      (fun y hy => (hq y hy).trans h2))
  · exact three_owner_many_triples_min_five hc hS hA hind
      (fun y hy => by rw [hq y hy]; exact h3)

/-- Exact mixed-domain contradiction for three independent owners.
No density premise is needed for this mixed entrance. -/
theorem three_independent_mixed_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hA : (FiveVertices G).card = 3)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    (hmixed : (degreeClass G 3).Nonempty ∨ (degreeClass G 4).Nonempty) : False := by
  have hmin := three_independent_min_five hc hS hA hind
  rcases hmixed with ⟨v,hv⟩ | ⟨v,hv⟩
  · have hd := (mem_degreeClass G v 3).1 hv
    have h := hmin v
    omega
  · have hd := (mem_degreeClass G v 4).1 hv
    have h := hmin v
    omega

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.three_independent_min_five
#print axioms Main7A2.Lean1R143.three_independent_mixed_impossible
