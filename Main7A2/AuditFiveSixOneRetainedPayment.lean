import Main7A2.AuditFiveSixOneRetainedCapacity
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A retained ordinary full support is sufficient for payment
at a five-vertex with three or more physical full neighbours. -/
theorem five_six_one_retained_ordinary_payment (hc : SevenCritical G)
    {x y w s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hw : G.degree w = 7) (hs : G.degree s = 6) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (l : (FanRoot G x y).Adj y s)
    (hf : φ.colour f ∉ commonPresent φ) (hl : φ.colour l ∉ commonPresent φ)
    (hnC : w ∉ clmzC G)
    (hcount : 3 ≤ (fullNeighbours G y).card) :
    (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ) ≤
      clmzCharge G y := by
  classical
  have hxw : x ≠ w := by intro h; rw [h,hw] at hx; omega
  have hL := five_six_one_retained_support_card hc e hx hy hxw f.ne hs hsx φ f l hf hl
  have hGd : w ∈ GoodFiveSlots G y :=
    mem_filter.mpr ⟨(mem_fullNeighbours G y w).2 ⟨(fanRoot_adj_iff.mp f).1,hw⟩,hL,hnC⟩
  have hpos := card_pos.mpr (show (GoodFiveSlots G y).Nonempty from ⟨w,hGd⟩)
  by_cases h4 : ∃ v, G.Adj v y ∧ G.degree v = 4
  · obtain ⟨v,ev,hv⟩ := h4
    exact five_payment_tight_45 hc hv hy ev
  · have hn : ∀ v, G.Adj y v → G.degree v ≠ 4 := by
      intro v ev hv
      exact h4 ⟨v,ev.symm,hv⟩
    exact five_payment_of_weighted_capacity_R42 hc hy hn (by omega)

/-- In a genuine unpaid table with a retained six stem and at
least three full neighbours, every retained full support is special. -/
theorem five_six_unpaid_retained_full_special (hc : SevenCritical G)
    {x y w s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hw : G.degree w = 7) (hs : G.degree s = 6) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (l : (FanRoot G x y).Adj y s)
    (hf : φ.colour f ∉ commonPresent φ) (hl : φ.colour l ∉ commonPresent φ)
    (hcount : 3 ≤ (fullNeighbours G y).card)
    (hunpaid : clmzCharge G y <
      (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ)) :
    w ∈ clmzC G := by
  by_contra h
  exact (not_lt_of_ge (five_six_one_retained_ordinary_payment hc e hx hy hw hs hsx
    φ f l hf hl h hcount)) hunpaid

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_one_retained_ordinary_payment
#print axioms Main7A2.AuditSpecial.five_six_unpaid_retained_full_special
