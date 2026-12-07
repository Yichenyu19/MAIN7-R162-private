import Main7A2.AuditFiveSixUnpaidChain
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If a common six stem is separated from the other root on
an outside/common chain, swapping at that root gives two retained
six stems, provided the old retained stem is protected. -/
theorem five_six_cross_root_swap_payment (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hs : φ.colour R.stemS ∉ commonPresent φ)
    (ht : φ.colour R.stemT ∈ commonPresent φ)
    {m : Fin 7} (hm : φ.Missing x m) (hne : φ.colour R.stemS ≠ m)
    (hsep : ¬ (φ.twoColour m (φ.colour R.stemT)).Reachable x y) :
    (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ) ≤
      clmzCharge G y := by
  classical
  let b := φ.colour R.stemT
  let k := φ.colour R.stemS
  have hk : φ.Missing x k := by
    by_contra h
    exact hs (mem_filter.mpr ⟨mem_univ _,h,fun h' => h' R.stemS rfl⟩)
  have hkb : k ≠ b := by
    intro h
    apply hs
    change k ∈ commonPresent φ
    rw [h]
    exact ht
  let ψ := φ.kempeSwap m b x
  have hb' : ψ.Missing x b :=
    (φ.missing_kempeSwap m b b x x SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hm)
  have hk' : ψ.Missing x k :=
    (φ.missing_kempeSwap m b k x x SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_of_ne_of_ne hne hkb]; exact hk)
  have hs' : ψ.colour R.stemS = k :=
    φ.kempeSwap_colour_of_not_reachable m b R.stemS hsep
  have ht' : ψ.colour R.stemT = b :=
    φ.kempeSwap_colour_of_not_reachable m b R.stemT hsep
  exact TwoSixTable.five_payment (R := R)
    ⟨ψ,fun h => (mem_filter.mp h).2.1 (hs'.symm ▸ hk'),
      fun h => (mem_filter.mp h).2.1 (ht'.symm ▸ hb')⟩ hc

/-- The unpaid branch forces the common six stem onto every
protected cross-root component. -/
theorem five_six_unpaid_cross_root_link (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hs : φ.colour R.stemS ∉ commonPresent φ)
    (ht : φ.colour R.stemT ∈ commonPresent φ)
    {m : Fin 7} (hm : φ.Missing x m) (hne : φ.colour R.stemS ≠ m)
    (hunpaid : clmzCharge G y <
      (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ)) :
    (φ.twoColour m (φ.colour R.stemT)).Reachable x y := by
  by_contra h
  exact (not_lt_of_ge (five_six_cross_root_swap_payment hc R φ hs ht hm hne h)) hunpaid


end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_cross_root_swap_payment
#print axioms Main7A2.AuditSpecial.five_six_unpaid_cross_root_link
