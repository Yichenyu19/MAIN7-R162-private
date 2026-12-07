import Main7A2.AuditFiveSixBothCommonClosure
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Three physical six neighbours of a five vertex suffice for
the complete adjusted payment, without a colour-table premise. -/
theorem five_three_six_payment (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t) :
    (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ) ≤
      clmzCharge G y := by
  classical
  by_contra hn
  have hu : FiveUnpaid G y := lt_of_not_ge hn
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.edge
  have h4 : ∀ v, G.Adj y v → G.degree v ≠ 4 := by
    intro v ev hv
    have hne : x ≠ v := by
      intro h
      have hx := R.dx
      rw [h,hv] at hx
      omega
    have h := tight_other_neighbours_full G hc ev (by rw [R.dy,hv]) R.edge.symm hne
    have hx := R.dx
    omega
  have hfull := five_full_count_ge_two_R41 hc R.dy
  apply hn
  apply five_payment_of_good_capacity hc R.dy h4 (fullNeighbours G y) (subset_refl _)
  · intro w hw
    obtain ⟨eyw,hw7⟩ := (mem_fullNeighbours G y w).1 hw
    have hwx : w ≠ x := by intro h; rw [h,R.dx] at hw7; omega
    have hws : w ≠ s := by intro h; rw [h,R.ds] at hw7; omega
    have hwt : w ≠ t := by intro h; rw [h,R.dt] at hw7; omega
    have f := (fanRoot_adj_of_ne eyw.symm hwx eyw.ne.symm).symm
    have hf : φ.colour f ∉ commonPresent φ := by
      rw [unpaid_six_common_palette hc R φ hu]
      simp only [mem_insert,mem_singleton]
      exact fun h => h.elim (φ.proper f R.stemS hws) (φ.proper f R.stemT hwt)
    have hL : lowHits G w = {y} := by
      ext z
      rw [mem_singleton]
      constructor
      · intro hz
        obtain ⟨ewz,hz5⟩ := (mem_lowHits G w z).1 hz
        by_contra hzy
        have hzx : z ≠ x := by intro h; rw [h,R.dx] at hz5; omega
        have g := fanRoot_adj_of_ne ewz.symm hzx hzy
        have hgcol := φ.symmetric g
        exact unpaid_three_six_no_remote_low hc R hwx.symm hzx.symm (Ne.symm hzy)
          hz5 φ f g.symm hf hu
      · intro h
        subst z
        exact (mem_lowHits G w y).2 ⟨eyw.symm,by rw [R.dy]⟩
    refine ⟨by simp [hL],?_⟩
    exact five_receiver_not_C (show FiveReceiver G w from ⟨hw7,y,R.dy,hL⟩)
  · omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_three_six_payment
