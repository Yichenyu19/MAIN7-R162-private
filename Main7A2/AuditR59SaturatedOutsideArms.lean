import Main7A2.AuditR59BFiveFiveClosed
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two outside legs on retained stems would need the same
five-root path endpoint for a spare missing colour. -/
theorem five_six_two_outside_arms_impossible (hc : SevenCritical G)
    {x y w u z t : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxu : x ≠ u) (hxz : x ≠ z) (hxt : x ≠ t)
    (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ)
    (hj : φ.colour j ∉ commonPresent φ) (hd : φ.colour d ∉ commonPresent φ) : False := by
  classical
  have hcount := φ.degree_add_fanMissing e y
  simp only [hy,or_true,ite_true] at hcount
  obtain ⟨p,hp,hpn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({φ.colour g,φ.colour d} : Finset (Fin 7)).card <
      (φ.retainedMissing univ y).card by
      have h := card_insert_le (φ.colour g) ({φ.colour d} : Finset (Fin 7))
      simp at h
      omega)
  have hpy := (mem_filter.mp hp).2
  have hgp : φ.colour g ≠ p := fun h => hpn (by simp [h])
  have hdp : φ.colour d ≠ p := fun h => hpn (by simp [h])
  have hc' := commonPresent_card hc e φ
  rw [hx,hy] at hc'
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (commonPresent φ).card by omega)
  have haz := (five_six_outside_arm_missing_common hc e hx hy hxw hxz hyz hz φ f g hf hg).2 a ha
  have hat := (five_six_outside_arm_missing_common hc e hx hy hxu hxt hyt ht φ j d hj hd).2 a ha
  have hpz : ¬ φ.Missing z p := fun h =>
    (mem_filter.mp (five_six_retained_arm_missing_subset hc e hx hy hxw hxz hyz φ f g hf hg h)).2.2 hpy
  have hpt : ¬ φ.Missing t p := fun h =>
    (mem_filter.mp (five_six_retained_arm_missing_subset hc e hx hy hxu hxt hyt φ j d hj hd h)).2.2 hpy
  have hzy := five_six_outside_arm_link_y hc e hx hy hxw hxz hyz hz φ f g hf hg hpy ha hgp
  have hty := five_six_outside_arm_link_y hc e hx hy hxu hxt hyt ht φ j d hj hd hpy ha hdp
  exact φ.three_kempe_ends_separate hyz hyt hzt
    (NearOrbit.endpoint_of_missing_present φ hpy (mem_filter.mp ha).2.2)
    (NearOrbit.endpoint_of_present_missing φ hpz haz)
    (NearOrbit.endpoint_of_present_missing φ hpt hat) hzy.symm hty.symm

/-- An outside and a common leg at the same retained support cannot
have a five-root missing colour at the common end other than the
outside leg's actual colour. -/
theorem five_six_common_leg_no_y_missing_except (hc : SevenCritical G)
    {x y w z t : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hxt : x ≠ t)
    (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (d : (FanRoot G x y).Adj w t)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ)
    (hd : φ.colour d ∈ commonPresent φ)
    {p : Fin 7} (hpy : φ.Missing y p) (hgp : φ.colour g ≠ p)
    (hpt : φ.Missing t p) : False := by
  classical
  let a := φ.colour d
  have haz := (five_six_outside_arm_missing_common hc e hx hy hxw hxz hyz hz φ f g hf hg).2 a hd
  have hpz : ¬ φ.Missing z p := fun h =>
    (mem_filter.mp (five_six_retained_arm_missing_subset hc e hx hy hxw hxz hyz φ f g hf hg h)).2.2 hpy
  have hat : ¬ φ.Missing t a := fun h => h d.symm (φ.symmetric d.symm)
  have hzy := five_six_outside_arm_link_y hc e hx hy hxw hxz hyz hz φ f g hf hg hpy hd hgp
  have hsep : ¬ (φ.twoColour p a).Reachable t y := by
    intro h
    exact φ.three_kempe_ends_separate hyz hyt hzt
      (NearOrbit.endpoint_of_missing_present φ hpy (mem_filter.mp hd).2.2)
      (NearOrbit.endpoint_of_present_missing φ hpz haz)
      (NearOrbit.endpoint_of_missing_present φ hpt hat) hzy.symm h.symm
  let ψ := φ.kempeSwap p a t
  have hR := common_outside_swap_preserve hc e φ hd (.inr rfl) hpy hsep
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable p a f hsep]
    exact hf
  have hga : φ.colour g ≠ a := fun h => hg (h.symm ▸ hd)
  have hgc : ψ.colour g = φ.colour g := by
    by_cases h : (φ.twoColour p a).Reachable t w
    · rw [φ.kempeSwap_colour_of_reachable p a g h,Equiv.swap_apply_of_ne_of_ne hgp hga]
    · exact φ.kempeSwap_colour_of_not_reachable p a g h
  have htw : (φ.twoColour p a).Reachable t w :=
    (show (φ.twoColour p a).Adj t w from ⟨d.symm,.inr (φ.symmetric d.symm)⟩).reachable
  have hdc : ψ.colour d = p := by
    rw [φ.kempeSwap_colour_of_reachable p a d htw]
    exact Equiv.swap_apply_right p a
  have hg' : ψ.colour g ∉ commonPresent ψ := by rw [hR,hgc]; exact hg
  have hd' : ψ.colour d ∉ commonPresent ψ := by
    rw [hR,hdc]
    exact fun h => (mem_filter.mp h).2.2 hpy
  exact five_six_two_outside_arms_impossible hc e hx hy hxw hxw hxz hxt hyz hyt hzt
    hz ht ψ f g f d hf' hg' hf' hd'

/-- All outside vacancies of a common low end must equal the
single outside leg at that support. -/
theorem five_six_common_leg_outside_missing_eq (hc : SevenCritical G)
    {x y w z t : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hxt : x ≠ t)
    (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (d : (FanRoot G x y).Adj w t)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ)
    (hd : φ.colour d ∈ commonPresent φ)
    {m : Fin 7} (hmout : m ∉ commonPresent φ) (hmt : φ.Missing t m) :
    m = φ.colour g := by
  classical
  by_contra hmg
  by_cases hmy : φ.Missing y m
  · exact five_six_common_leg_no_y_missing_except hc e hx hy hxw hxz hxt hyz hyt hzt
      hz ht φ f g d hf hg hd hmy (Ne.symm hmg) hmt
  have hmx : φ.Missing x m := by
    by_contra h
    exact hmout (mem_filter.mpr ⟨mem_univ _,h,hmy⟩)
  have hcount := φ.degree_add_fanMissing e y
  simp only [hy,or_true,ite_true] at hcount
  obtain ⟨p,hp,hpn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({φ.colour g} : Finset (Fin 7)).card <
      (φ.retainedMissing univ y).card by simp; omega)
  have hpy := (mem_filter.mp hp).2
  have hgp : φ.colour g ≠ p := fun h => hpn (by simp [h])
  have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
  obtain ⟨_,hsep⟩ := five_six_exterior_outside_swap hc e φ hxt.symm hyt.symm hmx hpy (.inl hmt)
  let ψ := φ.kempeSwap m p t
  have hR := common_palette_swap_outside hc e φ t hmout hpout
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable m p f hsep]
    exact hf
  have hgc : ψ.colour g = φ.colour g := by
    by_cases h : (φ.twoColour m p).Reachable t w
    · rw [φ.kempeSwap_colour_of_reachable m p g h,Equiv.swap_apply_of_ne_of_ne (Ne.symm hmg) hgp]
    · exact φ.kempeSwap_colour_of_not_reachable m p g h
  have hd' : ψ.colour d ∈ commonPresent ψ := by
    rw [hR,outside_swap_common_edge_fixed hc e φ hmx hpy t d hd]
    exact hd
  have hg' : ψ.colour g ∉ commonPresent ψ := by rw [hR,hgc]; exact hg
  have hpy' : ψ.Missing y p :=
    (φ.missing_kempeSwap_of_not_reachable m p p t y hsep).2 hpy
  have hpt' : ψ.Missing t p :=
    (φ.missing_kempeSwap m p p t t SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hmt)
  exact five_six_common_leg_no_y_missing_except hc e hx hy hxw hxz hxt hyz hyt hzt
    hz ht ψ f g d hf' hg' hd' hpy' (hgc.trans_ne hgp) hpt'

theorem five_six_common_leg_missing_outside_colour (hc : SevenCritical G)
    {x y w z t : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hxt : x ≠ t)
    (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (d : (FanRoot G x y).Adj w t)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ)
    (hd : φ.colour d ∈ commonPresent φ) : φ.Missing t (φ.colour g) := by
  classical
  have hc' := commonPresent_card hc e φ
  rw [hx,hy] at hc'
  have hcount := φ.degree_add_fanMissing e t
  simp only [hxt.symm,hyt.symm,or_self,ite_false,Nat.add_zero] at hcount
  obtain ⟨m,hm,hmn⟩ := exists_mem_notMem_of_card_lt_card
    (show ((commonPresent φ).erase (φ.colour d)).card <
      (φ.retainedMissing univ t).card by rw [card_erase_of_mem hd]; omega)
  have hmt := (mem_filter.mp hm).2
  have hmout : m ∉ commonPresent φ := by
    intro h
    exact hmn (mem_erase.mpr ⟨fun he => hmt d.symm ((φ.symmetric d.symm).trans he.symm),h⟩)
  have he := five_six_common_leg_outside_missing_eq hc e hx hy hxw hxz hxt hyz hyt hzt
    hz ht φ f g d hf hg hd hmout hmt
  exact he ▸ hmt

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_two_outside_arms_impossible
#print axioms Main7A2.AuditSpecial.five_six_common_leg_no_y_missing_except
#print axioms Main7A2.AuditSpecial.five_six_common_leg_outside_missing_eq
#print axioms Main7A2.AuditSpecial.five_six_common_leg_missing_outside_colour
