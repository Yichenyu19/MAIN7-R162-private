import Main7A2.AuditFiveSixCommonComponent
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The unpaid one-retained branch forces every remote low leg
on a retained stem into the SAME component through the five root,
not just a component with the same pair of colours. -/
theorem five_six_unpaid_all_retained_legs_chain (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hs : φ.colour R.stemS ∉ commonPresent φ)
    (hunpaid : clmzCharge G y <
      (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ)) :
    ∃ a : Fin 7, φ.Missing s a ∧ a ∈ commonPresent φ ∧
      φ.colour R.stemT ∈ commonPresent φ ∧ a ≠ φ.colour R.stemT ∧
      (φ.twoColour a (φ.colour R.stemT)).Reachable s y ∧
      ∀ {w z : V}, x ≠ w → x ≠ z → y ≠ z → G.degree z ≤ 5 →
        ∀ (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z),
          φ.colour f ∉ commonPresent φ →
          φ.colour g = φ.colour R.stemT ∧
            (φ.twoColour a (φ.colour R.stemT)).Reachable y z := by
  classical
  obtain ⟨a,ha,haR,hbR,hab,hsy⟩ := five_six_unpaid_common_chain hc R φ hs hunpaid
  refine ⟨a,ha,haR,hbR,hab,hsy,?_⟩
  intro w z hxw hxz hyz hz f g hf
  have hgR := five_six_one_retained_six_no_double_arm hc R.edge R.dx R.dy
    hxw hxz hyz hz R.ds R.sx φ f g R.stemS hf hs
  have hga := five_six_one_retained_leg_ne hc R.edge R.dx R.dy
    hxw hxz hyz hz R.ds R.sx φ f g R.stemS hf hs ha
  have hcard := commonPresent_card hc R.edge φ
  have h2 : (commonPresent φ).card = 2 := by
    have hx := R.dx
    have hy := R.dy
    omega
  have h1 : ((commonPresent φ).erase a).card ≤ 1 := by
    rw [card_erase_of_mem haR,h2]
  have hg : φ.colour g = φ.colour R.stemT :=
    card_le_one.mp h1 _ (mem_erase.mpr ⟨hga,hgR⟩) _
      (mem_erase.mpr ⟨hab.symm,hbR⟩)
  have hsz := five_six_one_retained_leg_component hc R.edge R.dx R.dy
    hxw hxz hyz hz R.ds R.sx φ f g R.stemS hf hs ha
  rw [hg] at hsz
  exact ⟨hg,hsy.symm.trans hsz⟩

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_unpaid_all_retained_legs_chain
