import Main7A2.AuditFiveSixCommonLeafClosure
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Any remote low leg on a retained stem pays the five root
in the three-six-neighbour fan. No root migration is assumed. -/
theorem five_six_retained_remote_leg_payment (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hs : φ.colour R.stemS ∉ commonPresent φ) :
    (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ) ≤
      clmzCharge G y := by
  by_contra hn
  have hu := lt_of_not_ge hn
  obtain ⟨a,ha,haR,hbR,hab,hsy,hlegs⟩ :=
    five_six_unpaid_all_retained_legs_chain hc R φ hs hu
  have hcol := (hlegs hxw hxz hyz hz f g hf).1
  exact five_six_common_leaf_no_remote_leg hc R hxw hxz hyz hz φ f g hf hs hcol

/-- Every physical retained support in the unpaid fan is private.
This improves lowHits ≤ 2 to the exact singleton. -/
theorem five_six_unpaid_retained_support_private (hc : SevenCritical G)
    {x y s t w : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w)
    (hf : φ.colour f ∉ commonPresent φ)
    (hs : φ.colour R.stemS ∉ commonPresent φ)
    (hunpaid : clmzCharge G y <
      (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ)) :
    lowHits G w = {y} := by
  classical
  ext z
  rw [mem_singleton]
  constructor
  · intro hz
    obtain ⟨ewz,hz5⟩ := (mem_lowHits G w z).1 hz
    by_contra hzy
    have hxz : x ≠ z := by
      intro h
      rw [← h,R.dx] at hz5
      omega
    have g := fanRoot_adj_of_ne ewz hxw.symm f.ne.symm
    exact (not_lt_of_ge (five_six_retained_remote_leg_payment hc R hxw hxz (Ne.symm hzy)
      hz5 φ f g hf hs)) hunpaid
  · intro h
    subst z
    exact (mem_lowHits G w y).2 ⟨(fanRoot_adj_iff.mp f).1.symm,by rw [R.dy]⟩

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_retained_remote_leg_payment
#print axioms Main7A2.AuditSpecial.five_six_unpaid_retained_support_private
