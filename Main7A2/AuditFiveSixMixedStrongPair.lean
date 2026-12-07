import Main7A2.AuditFiveSixMigratedArm
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem five_six_mixed_strong_pair_links (hc : SevenCritical G)
    {x y s w u z t : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hs : G.degree s = 6) (hsx : s ≠ x)
    (hxw : x ≠ w) (hxu : x ≠ u) (hsu : s ≠ u) (hws : w ≠ s)
    (hxz : x ≠ z) (hxt : x ≠ t) (hst : s ≠ t) (hyz : y ≠ z) (hyt : y ≠ t)
    (hz : G.degree z ≤ 4) (ht : G.degree t ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (l : (FanRoot G x y).Adj y s) (f : (FanRoot G x y).Adj y w)
    (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hl : φ.colour l ∉ commonPresent φ) (hf : φ.colour f ∉ commonPresent φ)
    (ha : φ.Missing s (φ.colour j)) :
    φ.colour g ∈ commonPresent φ ∧ φ.colour g = φ.colour d ∧
      ∀ p : Fin 7, φ.Missing y p →
        (φ.twoColour p (φ.colour g)).Reachable z y ∧
        (φ.twoColour p (φ.colour g)).Reachable t y := by
  classical
  obtain ⟨hdR,hda,htL⟩ := five_six_migrated_strong_arm hc e hx hy hs hsx
    hxu hsu hxt hst hyt ht φ l f j d hl hf hws ha
  have haR := five_six_retained_six_missing hc e hx hy hs hsx φ l hl ha
  have hgR := five_six_strong_arm_common hc e hx hy hxw hxz hyz hz φ f g hf
  have hga := five_six_one_retained_leg_ne hc e hx hy hxw hxz hyz (by omega : G.degree z ≤ 5)
    hs hsx φ f g l hf hl ha
  have hR := commonPresent_card hc e φ
  rw [hx,hy] at hR
  have hcard : ((commonPresent φ).erase (φ.colour j)).card ≤ 1 := by
    rw [card_erase_of_mem haR]
    omega
  have hgd := card_le_one.mp hcard _ (mem_erase.mpr ⟨hga,hgR⟩) _
    (mem_erase.mpr ⟨hda,hdR⟩)
  refine ⟨hgR,hgd,?_⟩
  intro p hp
  exact ⟨five_six_strong_leg_link_y hc e hx hy hxw hxz hyz hz φ f g hf hp,
    by rw [hgd]; exact htL p hp⟩

theorem five_six_mixed_strong_pair_no_shared_y (hc : SevenCritical G)
    {x y s w u z t : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hs : G.degree s = 6) (hsx : s ≠ x)
    (hxw : x ≠ w) (hxu : x ≠ u) (hsu : s ≠ u) (hws : w ≠ s)
    (hxz : x ≠ z) (hxt : x ≠ t) (hst : s ≠ t) (hyz : y ≠ z) (hyt : y ≠ t)
    (hzt : z ≠ t) (hz : G.degree z ≤ 4) (ht : G.degree t ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (l : (FanRoot G x y).Adj y s) (f : (FanRoot G x y).Adj y w)
    (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hl : φ.colour l ∉ commonPresent φ) (hf : φ.colour f ∉ commonPresent φ)
    (ha : φ.Missing s (φ.colour j)) {p : Fin 7}
    (hp : φ.Missing y p) (hpz : φ.Missing z p) (hpt : φ.Missing t p) : False := by
  obtain ⟨hgR,hgd,hlink⟩ := five_six_mixed_strong_pair_links hc e hx hy hs hsx hxw hxu hsu hws
    hxz hxt hst hyz hyt hz ht φ l f g j d hl hf ha
  obtain ⟨hzL,htL⟩ := hlink p hp
  exact φ.three_kempe_ends_separate hyz hyt hzt
    (NearOrbit.endpoint_of_missing_present φ hp (mem_filter.mp hgR).2.2)
    (NearOrbit.endpoint_of_missing_present φ hpz (fun h => h g.symm (φ.symmetric g.symm)))
    (NearOrbit.endpoint_of_missing_present φ hpt (fun h => h d.symm ((φ.symmetric d.symm).trans hgd.symm)))
    hzL.symm htL.symm

theorem five_six_mixed_strong_pair_no_shared_outside (hc : SevenCritical G)
    {x y s w u z t : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hs : G.degree s = 6) (hsx : s ≠ x)
    (hxw : x ≠ w) (hxu : x ≠ u) (hsu : s ≠ u) (hws : w ≠ s)
    (hxz : x ≠ z) (hxt : x ≠ t) (hst : s ≠ t) (hyz : y ≠ z) (hyt : y ≠ t)
    (hzt : z ≠ t) (hz : G.degree z ≤ 4) (ht : G.degree t ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (l : (FanRoot G x y).Adj y s) (f : (FanRoot G x y).Adj y w)
    (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hl : φ.colour l ∉ commonPresent φ) (hf : φ.colour f ∉ commonPresent φ)
    (ha : φ.Missing s (φ.colour j)) {m : Fin 7}
    (hm : m ∉ commonPresent φ) (hmz : φ.Missing z m) (hmt : φ.Missing t m) : False := by
  classical
  by_cases hmy : φ.Missing y m
  · exact five_six_mixed_strong_pair_no_shared_y hc e hx hy hs hsx hxw hxu hsu hws
      hxz hxt hst hyz hyt hzt hz ht φ l f g j d hl hf ha hmy hmz hmt
  have hmx : φ.Missing x m := by
    by_contra h
    exact hm (mem_filter.mpr ⟨mem_univ _,h,hmy⟩)
  have hycount := φ.degree_add_fanMissing e y
  simp only [hy,or_true,ite_true] at hycount
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  have hpy := (mem_filter.mp hp).2
  have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
  have hroot := φ.reachable_missing_of_uncolourable hc.no_seven_colour m p hmx hpy
  obtain ⟨hsz,_⟩ := five_six_exterior_outside_swap hc e φ hxz.symm hyz.symm
    hmx hpy (.inl hmz)
  obtain ⟨hst',_⟩ := five_six_exterior_outside_swap hc e φ hxt.symm hyt.symm
    hmx hpy (.inl hmt)
  let ψ := φ.kempeSwap m p x
  have hf' := outside_swap_keeps_outside hc e φ x hm hpout f hf
  have hl' := outside_swap_keeps_outside hc e φ x hm hpout l hl
  have haR := five_six_retained_six_missing hc e hx hy hs hsx φ l hl ha
  have hj' := outside_swap_common_edge_fixed hc e φ hmx hpy x j haR
  have ha' : ψ.Missing s (ψ.colour j) := by
    rw [hj']
    by_cases hr : (φ.twoColour m p).Reachable x s
    · apply (φ.missing_kempeSwap m p (φ.colour j) x s hr).2
      have h1 : φ.colour j ≠ m := fun he => hm (he ▸ haR)
      have h2 : φ.colour j ≠ p := fun he => hpout (he ▸ haR)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact ha
    · exact (φ.missing_kempeSwap_of_not_reachable m p (φ.colour j) x s hr).2 ha
  have hmy' : ψ.Missing y m :=
    (φ.missing_kempeSwap m p m x y hroot).2
      (by rw [Equiv.swap_apply_left]; exact hpy)
  have hmz' : ψ.Missing z m :=
    (φ.missing_kempeSwap_of_not_reachable m p m x z (fun h => hsz h.symm)).2 hmz
  have hmt' : ψ.Missing t m :=
    (φ.missing_kempeSwap_of_not_reachable m p m x t (fun h => hst' h.symm)).2 hmt
  exact five_six_mixed_strong_pair_no_shared_y hc e hx hy hs hsx hxw hxu hsu hws
    hxz hxt hst hyz hyt hzt hz ht ψ l f g j d hl' hf' ha' hmy' hmz' hmt'

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_mixed_strong_pair_links
#print axioms Main7A2.AuditSpecial.five_six_mixed_strong_pair_no_shared_y
#print axioms Main7A2.AuditSpecial.five_six_mixed_strong_pair_no_shared_outside
