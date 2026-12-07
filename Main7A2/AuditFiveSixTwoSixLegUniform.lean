import Main7A2.AuditFiveSixTwoSixColourLock
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A low leg in the opposite common colour cannot end at a
vacancy of the five root when a same-stem-colour low arm exists. -/
theorem unpaid_two_six_opposite_leg_no_y_missing (hc : SevenCritical G)
    {x y s w u z t : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxu : x ≠ u)
    (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hf : φ.colour f ∉ commonPresent φ) (hj : φ.colour j ∉ commonPresent φ)
    (hg : φ.colour g = φ.colour R.stemS)
    (hd : φ.colour d ≠ φ.colour R.stemS)
    {p : Fin 7} (hp : φ.Missing y p) (hpt : φ.Missing t p)
    (hu : FiveUnpaid G y) : False := by
  classical
  obtain ⟨b,hb,hba,hbs⟩ := unpaid_two_six_same_arm_leaf_missing_other hc R hxw hxz hyz hz φ f g hf hg hu
  have hdR := unpaid_two_six_no_outside_leg hc R hxu hxt hyt ht φ j d hj hu
  have haR := R.common hc φ hu
  have hcard := commonPresent_card hc R.edge φ
  rw [R.dx,R.dy] at hcard
  have h1 : ((commonPresent φ).erase (φ.colour R.stemS)).card ≤ 1 := by
    rw [card_erase_of_mem haR]
    omega
  have hdb : φ.colour d = b := card_le_one.mp h1 _ (mem_erase.mpr ⟨hd,hdR⟩) _ (mem_erase.mpr ⟨hba,hb⟩)
  have hsp : ¬ φ.Missing s p := unpaid_two_six_arm_leaf_present_y hc R hxw hxz hyz hz φ f g hf hg hp hu
  have hsL := unpaid_two_six_same_arm_leaf_link hc R hxw hxz hyz hz φ f g hf hg hb hbs hp hu
  have htL := unpaid_two_six_leg_link_y hc R hxu hxt hyt ht φ j d hj hp hu
  rw [hdb] at htL
  have hst : s ≠ t := by intro h; have hs := R.ds; rw [h] at hs; omega
  exact φ.three_kempe_ends_separate R.stemS.ne hyt hst
    (NearOrbit.endpoint_of_missing_present φ hp (mem_filter.mp hb).2.2)
    (NearOrbit.endpoint_of_present_missing φ hsp hbs)
    (NearOrbit.endpoint_of_missing_present φ hpt (fun h => h d.symm ((φ.symmetric d.symm).trans hdb)))
    hsL.symm htL.symm

/-- The two common colours cannot coexist as low-leg colours
on retained stems in an unpaid three-full/two-six fan. -/
theorem unpaid_two_six_opposite_leg_impossible (hc : SevenCritical G)
    {x y s w u z t : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxu : x ≠ u)
    (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hf : φ.colour f ∉ commonPresent φ) (hj : φ.colour j ∉ commonPresent φ)
    (hg : φ.colour g = φ.colour R.stemS)
    (hd : φ.colour d ≠ φ.colour R.stemS)
    (hu : FiveUnpaid G y) : False := by
  classical
  have haR := R.common hc φ hu
  have hdR := unpaid_two_six_no_outside_leg hc R hxu hxt hyt ht φ j d hj hu
  have hpalette : commonPresent φ = {φ.colour R.stemS,φ.colour d} := by
    have hcard := commonPresent_card hc R.edge φ
    rw [R.dx,R.dy] at hcard
    symm
    apply eq_of_subset_of_card_le
    · intro c h
      simp only [mem_insert,mem_singleton] at h
      rcases h with h | h
      · rw [h]; exact haR
      · rw [h]; exact hdR
    · rw [card_pair hd.symm]; omega
  have htcount := φ.degree_add_fanMissing R.edge t
  simp only [hxt.symm,hyt.symm,or_self,ite_false,Nat.add_zero] at htcount
  obtain ⟨m,hm,hmn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({φ.colour R.stemS} : Finset (Fin 7)).card <
      (φ.retainedMissing univ t).card by simp; omega)
  have hmt := (mem_filter.mp hm).2
  have hmout : m ∉ commonPresent φ := by
    rw [hpalette]
    simp only [mem_insert,mem_singleton]
    intro h
    rcases h with h | h
    · exact hmn (by simp [h])
    · exact hmt d.symm ((φ.symmetric d.symm).trans h.symm)
  have hmy : ¬ φ.Missing y m := fun h =>
    unpaid_two_six_opposite_leg_no_y_missing hc R hxw hxu hxz hxt hyz hyt hz ht
      φ f g j d hf hj hg hd h hmt hu
  have hmx : φ.Missing x m := by
    by_contra h
    exact hmout (mem_filter.mpr ⟨mem_univ _,h,hmy⟩)
  have hycount := φ.degree_add_fanMissing R.edge y
  simp only [R.dy,or_true,ite_true] at hycount
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  have hpy := (mem_filter.mp hp).2
  have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
  obtain ⟨_,hsep⟩ := five_six_exterior_outside_swap hc R.edge φ hxt.symm hyt.symm hmx hpy (.inl hmt)
  let ψ := φ.kempeSwap m p t
  have hf' := outside_swap_keeps_outside hc R.edge φ t hmout hpout f hf
  have hj' := outside_swap_keeps_outside hc R.edge φ t hmout hpout j hj
  have hg' := outside_swap_common_edge_fixed hc R.edge φ hmx hpy t g (hg.symm ▸ haR)
  have hd' := outside_swap_common_edge_fixed hc R.edge φ hmx hpy t d hdR
  have hs' := outside_swap_common_edge_fixed hc R.edge φ hmx hpy t R.stemS haR
  have hpy' : ψ.Missing y p :=
    (φ.missing_kempeSwap_of_not_reachable m p p t y hsep).2 hpy
  have hpt' : ψ.Missing t p :=
    (φ.missing_kempeSwap m p p t t SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hmt)
  exact unpaid_two_six_opposite_leg_no_y_missing hc R hxw hxu hxz hxt hyz hyt hz ht
    ψ f g j d hf' hj' (hg'.trans (hg.trans hs'.symm))
    (fun h => hd (hd'.symm.trans (h.trans hs'))) hpy' hpt' hu

/-- Any two physical low arms of retained stems use the same
colour in an unpaid three-full/two-six fan. -/
theorem unpaid_two_six_retained_legs_same (hc : SevenCritical G)
    {x y s w u z t : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxu : x ≠ u)
    (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hf : φ.colour f ∉ commonPresent φ) (hj : φ.colour j ∉ commonPresent φ)
    (hu : FiveUnpaid G y) : φ.colour g = φ.colour d := by
  classical
  by_contra hne
  have hgR := unpaid_two_six_no_outside_leg hc R hxw hxz hyz hz φ f g hf hu
  have hdR := unpaid_two_six_no_outside_leg hc R hxu hxt hyt ht φ j d hj hu
  have haR := R.common hc φ hu
  have hcard := commonPresent_card hc R.edge φ
  rw [R.dx,R.dy] at hcard
  have hpal : commonPresent φ = {φ.colour g,φ.colour d} := by
    symm
    apply eq_of_subset_of_card_le
    · intro c h
      simp only [mem_insert,mem_singleton] at h
      rcases h with h | h
      · rw [h]; exact hgR
      · rw [h]; exact hdR
    · rw [card_pair hne]; omega
  rw [hpal] at haR
  simp only [mem_insert,mem_singleton] at haR
  rcases haR with h | h
  · exact unpaid_two_six_opposite_leg_impossible hc R hxw hxu hxz hxt hyz hyt hz ht
      φ f g j d hf hj h.symm (fun hh => hne (h.symm.trans hh.symm)) hu
  · exact unpaid_two_six_opposite_leg_impossible hc R hxu hxw hxt hxz hyt hyz ht hz
      φ j d f g hj hf h.symm (fun hh => hne (hh.trans h)) hu

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.unpaid_two_six_opposite_leg_no_y_missing
#print axioms Main7A2.AuditSpecial.unpaid_two_six_opposite_leg_impossible
#print axioms Main7A2.AuditSpecial.unpaid_two_six_retained_legs_same
