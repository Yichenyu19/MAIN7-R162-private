import Main7A2.AuditFiveSixRemoteCrossLock
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In an unpaid table the common six leaf and a retained
remote low endpoint cannot share the other missing colour of
the six root. The physical root component protects both stems. -/
theorem five_six_unpaid_remote_six_missing_x_disjoint (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hs : φ.colour R.stemS ∉ commonPresent φ)
    (ht : φ.colour R.stemT ∈ commonPresent φ)
    (hcol : φ.colour g = φ.colour R.stemT)
    {m : Fin 7} (hmx : φ.Missing x m) (hne : φ.colour R.stemS ≠ m)
    (hmz : φ.Missing z m)
    (hunpaid : clmzCharge G y <
      (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ)) :
    ¬ φ.Missing t m := by
  classical
  intro hmt
  let b := φ.colour R.stemT
  have hbpX : ¬ φ.Missing x b := (mem_filter.mp ht).2.1
  have hbpT : ¬ φ.Missing t b := fun h => h R.stemT.symm (φ.symmetric R.stemT.symm)
  have hbpZ : ¬ φ.Missing z b := fun h => h g.symm ((φ.symmetric g.symm).trans hcol)
  have hxy := five_six_unpaid_cross_root_link hc R φ hs ht hmx hne hunpaid
  have hyt : (φ.twoColour m b).Reachable y t :=
    (show (φ.twoColour m b).Adj y t from ⟨R.stemT,.inr rfl⟩).reachable
  have htz : t ≠ z := by
    intro h
    have ht' := R.dt
    rw [h] at ht'
    omega
  have hsepX : ¬ (φ.twoColour m b).Reachable z x := by
    intro hr
    exact φ.three_kempe_ends_separate R.tx.symm hxz htz
      (NearOrbit.endpoint_of_missing_present φ hmx hbpX)
      (NearOrbit.endpoint_of_missing_present φ hmt hbpT)
      (NearOrbit.endpoint_of_missing_present φ hmz hbpZ) (hxy.trans hyt) hr.symm
  have hsepY : ¬ (φ.twoColour m b).Reachable z y :=
    fun h => hsepX (h.trans hxy.symm)
  let ψ := φ.kempeSwap m b z
  have hR : commonPresent ψ = commonPresent φ :=
    common_outside_swap_preserve hc R.edge φ ht (.inl rfl) hmx hsepX
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable m b f hsepY]
    exact hf
  have hs' : ψ.colour R.stemS ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable m b R.stemS hsepY]
    exact hs
  have hzw : (φ.twoColour m b).Reachable z w :=
    (show (φ.twoColour m b).Adj z w from ⟨g.symm,.inr ((φ.symmetric g.symm).trans hcol)⟩).reachable
  have hmout : m ∉ commonPresent φ := fun h => (mem_filter.mp h).2.1 hmx
  have hg' : ψ.colour g ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_reachable m b g hzw,hcol]
    change Equiv.swap m b b ∉ commonPresent φ
    rw [Equiv.swap_apply_right]
    exact hmout
  exact hg' (five_six_one_retained_six_no_double_arm hc R.edge R.dx R.dy
    hxw hxz hyz hz R.ds R.sx ψ f g R.stemS hf' hs')

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_unpaid_remote_six_missing_x_disjoint
