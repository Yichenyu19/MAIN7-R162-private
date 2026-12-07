import Main7A2.AuditFiveSixCrossRootLock
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A low leg on a retained stem must be linked to the five root
in every cross-palette pair with a colour missing at the five root. -/
theorem five_six_retained_remote_cross_link (hc : SevenCritical G)
    {x y w z s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (hs : G.degree s = 6) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (l : (FanRoot G x y).Adj y s)
    (hf : φ.colour f ∉ commonPresent φ) (hl : φ.colour l ∉ commonPresent φ)
    {m : Fin 7} (hmy : φ.Missing y m) :
    (φ.twoColour m (φ.colour g)).Reachable z y := by
  classical
  let b := φ.colour g
  have hbR := five_six_one_retained_six_no_double_arm hc e hx hy hxw hxz hyz hz hs hsx
    φ f g l hf hl
  have hmout : m ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hmy
  by_contra hsep
  let ψ := φ.kempeSwap m b z
  have hR : commonPresent ψ = commonPresent φ :=
    common_outside_swap_preserve hc e φ hbR (.inr rfl) hmy hsep
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable m b f hsep]
    exact hf
  have hl' : ψ.colour l ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable m b l hsep]
    exact hl
  have hzw : (φ.twoColour m b).Reachable z w :=
    (show (φ.twoColour m b).Adj z w from ⟨g.symm,.inr (φ.symmetric g.symm)⟩).reachable
  have hg' : ψ.colour g ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_reachable m b g hzw]
    change Equiv.swap m b b ∉ commonPresent φ
    rw [Equiv.swap_apply_right]
    exact hmout
  exact hg' (five_six_one_retained_six_no_double_arm hc e hx hy hxw hxz hyz hz hs hsx
    ψ f g l hf' hl')

/-- The common six leaf presents every missing colour of the five
root when there is a retained remote low leg of its stem colour.
If both miss m, the physical (m,b) component is exactly the single
edge y-t, incompatible with the remote component lock. -/
theorem five_six_remote_common_leaf_present (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hs : φ.colour R.stemS ∉ commonPresent φ)
    (hcol : φ.colour g = φ.colour R.stemT)
    {m : Fin 7} (hmy : φ.Missing y m) :
    ¬ φ.Missing t m := by
  classical
  intro hmt
  let b := φ.colour R.stemT
  have hzy := five_six_retained_remote_cross_link hc R.edge R.dx R.dy hxw hxz hyz hz
    R.ds R.sx φ f g R.stemS hf hs hmy
  rw [hcol] at hzy
  have htz : t ≠ z := by
    intro h
    have ht := R.dt
    rw [h] at ht
    omega
  have hmem := NearOrbit.reachable_of_closed_slots φ m b ({y,t} : Set V) (by
    intro u hu c h
    have he : u = y ∨ u = t := by simpa using hu
    rcases he with rfl | rfl <;> rcases h with rfl | rfl
    · exact .inl hmy
    · exact .inr ⟨t,by simp,R.stemT,rfl⟩
    · exact .inl hmt
    · exact .inr ⟨y,by simp,R.stemT.symm,φ.symmetric R.stemT.symm⟩)
    (show y ∈ ({y,t} : Set V) by simp) hzy.symm
  have h : z = y ∨ z = t := by simpa using hmem
  exact h.elim (fun he => hyz he.symm) (fun he => htz he.symm)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_retained_remote_cross_link
#print axioms Main7A2.AuditSpecial.five_six_remote_common_leaf_present
