import Main7A2.AuditQuarticAllClosed
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

structure FiveFiveRoot (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) where
  edge : G.Adj x y
  dx : G.degree x = 5
  dy : G.degree y = 5

namespace FiveFiveRoot
variable {x y : V} (R : FiveFiveRoot G x y)
include R

theorem common_singleton (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    ∃ c : Fin 7, commonPresent φ = {c} :=
  AuditGeneralPalette.near_common_unique hc.no_seven_colour R.edge (by rw [R.dx,R.dy]) φ

theorem coverage (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c : Fin 7} (hcR : c ∈ commonPresent φ) {m : Fin 7} (hm : m ≠ c) :
    φ.Missing x m ∨ φ.Missing y m :=
  five_five_root_coverage hc R.edge R.dx R.dy φ c
    (mem_filter.mp hcR).2.1 (mem_filter.mp hcR).2.2 m hm

theorem retained_leg (hc : SevenCritical G)
    {w z : V} (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hz : G.degree z ≤ 5) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c : Fin 7} (hcR : c ∈ commonPresent φ)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ≠ c) : φ.colour g = c :=
  five_five_low_arm hc R.edge R.dx R.dy hxw hxz hyz hz φ c
    (mem_filter.mp hcR).2.1 (mem_filter.mp hcR).2.2 f g hf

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

/-- Two distinct retained low-arm endpoints cannot share a
five-side vacancy in the unique common-colour component. -/
theorem retained_pair_no_shared_y (hc : SevenCritical G)
    {w u z t : V} (hxw : x ≠ w) (hxu : x ≠ u)
    (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c p : Fin 7}
    (hcR : c ∈ commonPresent φ) (hp : φ.Missing y p)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hf : φ.colour f ≠ c) (hj : φ.colour j ≠ c)
    (hpz : φ.Missing z p) (hpt : φ.Missing t p) : False := by
  classical
  have hg := R.retained_leg hc hxw hxz hyz hz φ hcR f g hf
  have hd := R.retained_leg hc hxu hxt hyt ht φ hcR j d hj
  have hzL := R.retained_leg_link hc hxw hxz hyz hz φ hcR hp f g hf
  have htL := R.retained_leg_link hc hxu hxt hyt ht φ hcR hp j d hj
  exact φ.three_kempe_ends_separate hyz hyt hzt
    (NearOrbit.endpoint_of_missing_present φ hp (mem_filter.mp hcR).2.2)
    (NearOrbit.endpoint_of_missing_present φ hpz (fun h => h g.symm ((φ.symmetric g.symm).trans hg)))
    (NearOrbit.endpoint_of_missing_present φ hpt (fun h => h d.symm ((φ.symmetric d.symm).trans hd)))
    hzL.symm htL.symm

/-- Both physical remote endpoints of two retained low arms
have disjoint missing sets in the original seven-colour table. -/
theorem retained_pair_no_shared_missing (hc : SevenCritical G)
    {w u z t : V} (hxw : x ≠ w) (hxu : x ≠ u)
    (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c m : Fin 7}
    (hcR : c ∈ commonPresent φ)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hf : φ.colour f ≠ c) (hj : φ.colour j ≠ c)
    (hmz : φ.Missing z m) (hmt : φ.Missing t m) : False := by
  classical
  have hg := R.retained_leg hc hxw hxz hyz hz φ hcR f g hf
  have hmc : m ≠ c := fun h => hmz g.symm ((φ.symmetric g.symm).trans (hg.trans h.symm))
  rcases R.coverage hc φ hcR hmc with hmx | hmy
  · have hycount := φ.degree_add_fanMissing R.edge y
    simp only [R.dy,or_true,ite_true] at hycount
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
    have hpy := (mem_filter.mp hp).2
    have hroot := φ.reachable_missing_of_uncolourable hc.no_seven_colour m p hmx hpy
    obtain ⟨hsz,_⟩ := five_six_exterior_outside_swap hc R.edge φ hxz.symm hyz.symm hmx hpy (.inl hmz)
    obtain ⟨hst,_⟩ := five_six_exterior_outside_swap hc R.edge φ hxt.symm hyt.symm hmx hpy (.inl hmt)
    let ψ := φ.kempeSwap m p x
    have hmout : m ∉ commonPresent φ := fun h => (mem_filter.mp h).2.1 hmx
    have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
    obtain ⟨a,ha⟩ := R.common_singleton hc φ
    have he : a = c := (show c = a by simpa [ha] using hcR).symm
    have hpal : commonPresent φ = {c} := by rw [ha,he]
    have hfout : φ.colour f ∉ commonPresent φ := by simpa [hpal] using hf
    have hjout : φ.colour j ∉ commonPresent φ := by simpa [hpal] using hj
    have hR := common_palette_swap_outside hc R.edge φ x hmout hpout
    have hf' : ψ.colour f ≠ c := fun h =>
      (outside_swap_keeps_outside hc R.edge φ x hmout hpout f hfout) (h.symm ▸ (hR.symm ▸ hcR))
    have hj' : ψ.colour j ≠ c := fun h =>
      (outside_swap_keeps_outside hc R.edge φ x hmout hpout j hjout) (h.symm ▸ (hR.symm ▸ hcR))
    have hmy' : ψ.Missing y m :=
      (φ.missing_kempeSwap m p m x y hroot).2 (by rw [Equiv.swap_apply_left]; exact hpy)
    have hmz' : ψ.Missing z m :=
      (φ.missing_kempeSwap_of_not_reachable m p m x z (fun h => hsz h.symm)).2 hmz
    have hmt' : ψ.Missing t m :=
      (φ.missing_kempeSwap_of_not_reachable m p m x t (fun h => hst h.symm)).2 hmt
    exact R.retained_pair_no_shared_y hc hxw hxu hxz hxt hyz hyt hzt hz ht ψ (hR.symm ▸ hcR)
      hmy' f g j d hf' hj' hmz' hmt'
  · exact R.retained_pair_no_shared_y hc hxw hxu hxz hxt hyz hyt hzt hz ht φ hcR hmy f g j d hf hj hmz hmt

end FiveFiveRoot
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.common_singleton
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.coverage
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.retained_leg
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.retained_leg_link
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.retained_pair_no_shared_y
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.retained_pair_no_shared_missing
