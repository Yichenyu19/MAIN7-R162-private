import Main7A2.AuditFiveSixCommonArmClosure
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If the three-six-neighbour fan has at least one retained six
stem in an actual root table, all required five-side payments are
available. In the unpaid contradiction all physical full supports
are private, including the nonretained common stem. -/
theorem five_six_one_retained_payment_closed (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hs : φ.colour R.stemS ∉ commonPresent φ) :
    (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ) ≤
      clmzCharge G y := by
  classical
  by_contra hn
  have hu := lt_of_not_ge hn
  obtain ⟨a,ha,haR,hbR,hab,_⟩ := five_six_unpaid_common_chain hc R φ hs hu
  let T : CommonArmTable R a := ⟨φ,hs,ha,haR,hbR,hab⟩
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
    have hwt : w ≠ t := by intro h; rw [h,R.dt] at hw7; omega
    have f := (fanRoot_adj_of_ne eyw.symm hwx eyw.ne.symm).symm
    have hL : lowHits G w = {y} := by
      by_cases hf : φ.colour f ∉ commonPresent φ
      · exact five_six_unpaid_retained_support_private hc R hwx.symm φ f hf hs hu
      · have hf' : φ.colour f ∈ commonPresent φ := by simpa using hf
        have hfb : φ.colour f ≠ φ.colour R.stemT :=
          fun h => φ.proper f R.stemT hwt h
        change φ.colour f ∈ commonPresent T.col at hf'
        rw [T.palette hc] at hf'
        simp only [mem_insert,mem_singleton] at hf'
        have hfa : φ.colour f = a := hf'.resolve_right hfb
        ext z
        rw [mem_singleton]
        constructor
        · intro hz
          obtain ⟨ewz,hz5⟩ := (mem_lowHits G w z).1 hz
          by_contra hzy
          have hzx : z ≠ x := by intro h; rw [h,R.dx] at hz5; omega
          have hzs : z ≠ s := by intro h; rw [h,R.ds] at hz5; omega
          have g := fanRoot_adj_of_ne ewz.symm hzx hzy
          exact T.common_stem_no_remote hc hzx hzy hzs hz5 f g hfa
        · intro h
          subst z
          exact (mem_lowHits G w y).2 ⟨eyw.symm,by rw [R.dy]⟩
    refine ⟨by simp [hL],?_⟩
    exact five_receiver_not_C (show FiveReceiver G w from ⟨hw7,y,R.dy,hL⟩)
  · omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_one_retained_payment_closed
