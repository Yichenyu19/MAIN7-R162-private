import Main7A2.AuditC5TwoCleanPaymentClosed
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

structure FourSixRoot (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) where
  edge : G.Adj x y
  dx : G.degree x = 6
  dy : G.degree y = 4

namespace FourSixRoot
variable {x y : V} (R : FourSixRoot G x y)
include R

theorem common_singleton (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    ∃ c : Fin 7, commonPresent φ = {c} :=
  AuditGeneralPalette.near_common_unique hc.no_seven_colour R.edge (by rw [R.dx,R.dy]) φ

theorem retained_leg (hc : SevenCritical G)
    {w z : V} (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hz : G.degree z ≤ 5) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c : Fin 7} (hcR : c ∈ commonPresent φ)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ≠ c) : φ.colour g = c :=
  AuditGeneralPalette.near_tight_low_arm hc.no_seven_colour R.edge
    (by rw [R.dx,R.dy]) (by rw [R.dx]; decide) (by rw [R.dy]; decide)
    (by omega) hxw hxz hyz φ c (mem_filter.mp hcR).2.1 (mem_filter.mp hcR).2.2 f g hf

theorem retained_six_missing (hc : SevenCritical G)
    {s : V} (hs : G.degree s = 6) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c : Fin 7} (hcR : c ∈ commonPresent φ)
    (l : (FanRoot G x y).Adj y s) (hl : φ.colour l ≠ c) :
    φ.Missing s c := by
  classical
  let K := (univ : Finset (Fin 7)).erase c
  let H := φ.rootedRetention K
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sy,fy⟩ :=
    AuditGeneralPalette.near_tight_kernel hc.no_seven_colour R.edge
      (by rw [R.dx,R.dy]) (by rw [R.dx]; decide) (by rw [R.dy]; decide)
      φ c (mem_filter.mp hcR).2.1 (mem_filter.mp hcR).2.2
  have hls : H.Adj y s := .inl ⟨l,mem_erase.mpr ⟨hl,mem_univ _⟩⟩
  have hsF := fy s hls hsx
  have hle : F.degree s ≤ H.degree s := SimpleGraph.degree_le_of_le hFH
  have hcount := φ.degree_rootedRetention_add_missing K R.edge s
  simp only [hsx,l.ne.symm,or_self,ite_false,Nat.add_zero] at hcount
  have hk : K.card = 6 := by simp [K]
  have hsM : (φ.retainedMissing K s).card = 0 := by
    change H.degree s + (φ.retainedMissing K s).card = K.card at hcount
    omega
  obtain ⟨a,ha⟩ := six_missing_singleton R.edge hs hsx l.ne.symm φ
  have ham : φ.Missing s a := by
    have h : a ∈ φ.retainedMissing univ s := by rw [ha]; simp
    exact (mem_filter.mp h).2
  have he : a = c := by
    by_contra hn
    have hm : a ∈ φ.retainedMissing K s :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨hn,mem_univ _⟩,ham⟩
    have hp := card_pos.mpr (show (φ.retainedMissing K s).Nonempty from ⟨a,hm⟩)
    omega
  exact he ▸ ham

/-- Every retained low leg belongs to the root component for every
missing colour at the four-side. -/
theorem retained_leg_link (hc : SevenCritical G)
    {w z : V} (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hz : G.degree z ≤ 5) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c p : Fin 7} (hcR : c ∈ commonPresent φ) (hp : φ.Missing y p)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ≠ c) : (φ.twoColour p c).Reachable z y := by
  classical
  by_contra hsep
  have hg := R.retained_leg hc hxw hxz hyz hz φ hcR f g hf
  let ψ := φ.kempeSwap p c z
  have hR := common_outside_swap_preserve hc R.edge φ hcR (.inr rfl) hp hsep
  have hf' : ψ.colour f ≠ c := by
    rw [φ.kempeSwap_colour_of_not_reachable p c f hsep]
    exact hf
  have hzw : (φ.twoColour p c).Reachable z w :=
    (show (φ.twoColour p c).Adj z w from ⟨g.symm,.inr ((φ.symmetric g.symm).trans hg)⟩).reachable
  have hg' : ψ.colour g = p := by
    rw [φ.kempeSwap_colour_of_reachable p c g hzw,hg,Equiv.swap_apply_right]
  have h := R.retained_leg hc hxw hxz hyz hz ψ (hR.symm ▸ hcR) f g hf'
  exact (mem_filter.mp hcR).2.2 (hg'.symm.trans h ▸ hp)

end FourSixRoot
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.FourSixRoot.common_singleton
#print axioms Main7A2.AuditSpecial.FourSixRoot.retained_leg
#print axioms Main7A2.AuditSpecial.FourSixRoot.retained_six_missing
#print axioms Main7A2.AuditSpecial.FourSixRoot.retained_leg_link
