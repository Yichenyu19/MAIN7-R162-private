import Main7A2.R51CPaperInterface
open Finset Main7 Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- C R66, marked-quartic-budget, first inequality with exactly
the two local assumptions used by the proof. -/
theorem r51c_marked_quartic_budget (hc : SevenCritical G)
    {p s : V} (hp : G.degree p = 4) (hs : G.degree s = 6)
    (e : G.Adj p s) (hn5 : ∀ v, G.Adj p v → G.degree v ≠ 5) :
    2 ≤ ((ActualClean G).card:ℚ) + clmzCharge G p := by
  classical
  have hcap := r47c_six_private_clean_lower G hc hp hs e
  have hZ := card_filter_le (s := ActualClean G) (G.Adj s)
  have hP := card_filter_le (s := fullNeighbours G p) (fun w => (lowHits G w).card = 1)
  change (PrivateFourSlots G p).card ≤ (fullNeighbours G p).card at hP
  have hq : (4:ℚ) ≤ (PrivateFourSlots G p).card + (ActualClean G).card := by
    exact_mod_cast (show 4 ≤ (PrivateFourSlots G p).card + (ActualClean G).card by omega)
  have hpq : ((PrivateFourSlots G p).card:ℚ) ≤ (fullNeighbours G p).card := by exact_mod_cast hP
  have hμ := four_weighted_capacity_identity hc hp hn5
  have hh : (0:ℚ) ≤ (HalfFourSlots G p).card := by positivity
  linarith

/-- Equality in the same budget forces every full support private.
This exact local equality interface does not assume the no-five domain. -/
theorem r51c_marked_quartic_equality (hc : SevenCritical G)
    {p s : V} (hp : G.degree p = 4) (hs : G.degree s = 6)
    (e : G.Adj p s) (hn5 : ∀ v, G.Adj p v → G.degree v ≠ 5)
    (hb : ((ActualClean G).card:ℚ) + clmzCharge G p ≤ 2) :
    (PrivateFourSlots G p).card = (fullNeighbours G p).card ∧
    (ActualClean G).card + (fullNeighbours G p).card = 4 ∧
    clmzCharge G p = 2 - ((ActualClean G).card:ℚ) := by
  classical
  have hcap := r47c_six_private_clean_lower G hc hp hs e
  have hZ := card_filter_le (s := ActualClean G) (G.Adj s)
  have hP := card_filter_le (s := fullNeighbours G p) (fun w => (lowHits G w).card = 1)
  change (PrivateFourSlots G p).card ≤ (fullNeighbours G p).card at hP
  have hq : (4:ℚ) ≤ (PrivateFourSlots G p).card + (ActualClean G).card := by
    exact_mod_cast (show 4 ≤ (PrivateFourSlots G p).card + (ActualClean G).card by omega)
  have hpq : ((PrivateFourSlots G p).card:ℚ) ≤ (fullNeighbours G p).card := by exact_mod_cast hP
  have hμ := four_weighted_capacity_identity hc hp hn5
  have hh : (0:ℚ) ≤ (HalfFourSlots G p).card := by positivity
  have h1 : ((PrivateFourSlots G p).card:ℚ) = (fullNeighbours G p).card := by linarith
  have h2 : ((ActualClean G).card:ℚ) + (fullNeighbours G p).card = 4 := by linarith
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2,by linarith⟩

end Main7A2
#print axioms Main7A2.r51c_marked_quartic_budget
#print axioms Main7A2.r51c_marked_quartic_equality
