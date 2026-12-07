import Main7A2.AuditFiveSixBothCommonOpposite
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem unpaid_common_arm_link_y (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g = φ.colour R.stemS)
    {p : Fin 7} (hp : φ.Missing y p) (hu : FiveUnpaid G y) :
    (φ.twoColour p (φ.colour R.stemS)).Reachable z y := by
  classical
  by_contra hsep
  let a := φ.colour R.stemS
  have ha := unpaid_six_stem_common hc R φ hu
  let ψ := φ.kempeSwap p a z
  have hR := common_outside_swap_preserve hc R.edge φ ha (.inr rfl) hp hsep
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable p a f hsep]
    exact hf
  have hzw : (φ.twoColour p a).Reachable z w :=
    (show (φ.twoColour p a).Adj z w from ⟨g.symm,.inr ((φ.symmetric g.symm).trans hg)⟩).reachable
  have hg' : ψ.colour g = p := by
    rw [φ.kempeSwap_colour_of_reachable p a g hzw,hg,Equiv.swap_apply_right]
  have h := unpaid_both_common_no_outside_leg hc R hxw hxz hyz hz ψ f g hf' hu
  rw [hR,hg'] at h
  exact (mem_filter.mp h).2.2 hp

/-- A common low leg cannot have any missing colour of the five
root, since its endpoint competes with the opposite six leaf. -/
theorem unpaid_common_arm_no_shared_y_missing (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g = φ.colour R.stemS)
    {p : Fin 7} (hp : φ.Missing y p) (hpz : φ.Missing z p)
    (hu : FiveUnpaid G y) : False := by
  classical
  let a := φ.colour R.stemS
  have ha := unpaid_six_stem_common hc R φ hu
  have hta := unpaid_common_arm_other_leaf_missing hc R hxw hxz hyz hz φ f g hf hg hu
  have htp := unpaid_common_arm_other_leaf_present_y hc R hxw hxz hyz hz φ f g hf hg hp hu
  have haz : ¬ φ.Missing z a := fun h => h g.symm ((φ.symmetric g.symm).trans hg)
  have hzy := unpaid_common_arm_link_y hc R hxw hxz hyz hz φ f g hf hg hp hu
  have hzt : z ≠ t := by intro h; rw [h,R.dt] at hz; omega
  have hsep : ¬ (φ.twoColour p a).Reachable t y := by
    intro hr
    exact φ.three_kempe_ends_separate hyz R.stemT.ne hzt
      (NearOrbit.endpoint_of_missing_present φ hp (mem_filter.mp ha).2.2)
      (NearOrbit.endpoint_of_missing_present φ hpz haz)
      (NearOrbit.endpoint_of_present_missing φ htp hta) hzy.symm hr.symm
  have hsepZ : ¬ (φ.twoColour p a).Reachable t z := fun h => hsep (h.trans hzy)
  let ψ := φ.kempeSwap p a t
  have hR := common_outside_swap_preserve hc R.edge φ ha (.inr rfl) hp hsep
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable p a f hsep]
    exact hf
  have hs' := φ.kempeSwap_colour_of_not_reachable p a R.stemS hsep
  have hg' : ψ.colour g = φ.colour R.stemS := by
    rw [ψ.symmetric g,φ.kempeSwap_colour_of_not_reachable p a g.symm hsepZ,
      ← φ.symmetric g,hg]
  have hpy' : ψ.Missing y p :=
    (φ.missing_kempeSwap_of_not_reachable p a p t y hsep).2 hp
  have hpt' : ψ.Missing t p :=
    (φ.missing_kempeSwap p a p t t SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hta)
  exact unpaid_common_arm_other_leaf_present_y hc R hxw hxz hyz hz ψ f g hf'
    (hg'.trans hs'.symm) hpy' hu hpt'

/-- No common-coloured low leg survives in any unpaid three-six
fan: prepare a vacancy of the five root using a protected swap. -/
theorem unpaid_common_arm_impossible (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g = φ.colour R.stemS)
    (hu : FiveUnpaid G y) : False := by
  classical
  have hcount := φ.degree_add_fanMissing R.edge z
  simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hcount
  obtain ⟨m,hm,hmn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({φ.colour R.stemT} : Finset (Fin 7)).card <
      (φ.retainedMissing univ z).card by simp; omega)
  have hmz := (mem_filter.mp hm).2
  have hmb : m ≠ φ.colour R.stemT := fun h => hmn (by simp [h])
  have hma : m ≠ φ.colour R.stemS := by
    intro h
    exact hmz g.symm ((φ.symmetric g.symm).trans (hg.trans h.symm))
  have hmy : ¬ φ.Missing y m := fun h =>
    unpaid_common_arm_no_shared_y_missing hc R hxw hxz hyz hz φ f g hf hg h hmz hu
  have hmx : φ.Missing x m := by
    by_contra h
    have hR : m ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,h,hmy⟩
    rw [unpaid_six_common_palette hc R φ hu] at hR
    simp only [mem_insert,mem_singleton] at hR
    exact hR.elim hma hmb
  have hycount := φ.degree_add_fanMissing R.edge y
  simp only [R.dy,or_true,ite_true] at hycount
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  have hpy := (mem_filter.mp hp).2
  obtain ⟨_,hsep⟩ := five_six_exterior_outside_swap hc R.edge φ hxz.symm hyz.symm
    hmx hpy (.inl hmz)
  let ψ := φ.kempeSwap m p z
  have hmout : m ∉ commonPresent φ := fun h => (mem_filter.mp h).2.1 hmx
  have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
  have hf' := outside_swap_keeps_outside hc R.edge φ z hmout hpout f hf
  have hgc : φ.colour g ∈ commonPresent φ := hg.symm ▸ unpaid_six_stem_common hc R φ hu
  have hg' := outside_swap_common_edge_fixed hc R.edge φ hmx hpy z g hgc
  have hs' := φ.kempeSwap_colour_of_not_reachable m p R.stemS hsep
  have hpy' : ψ.Missing y p :=
    (φ.missing_kempeSwap_of_not_reachable m p p z y hsep).2 hpy
  have hpz' : ψ.Missing z p :=
    (φ.missing_kempeSwap m p p z z SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hmz)
  exact unpaid_common_arm_no_shared_y_missing hc R hxw hxz hyz hz ψ f g hf'
    (hg'.trans (hg.trans hs'.symm)) hpy' hpz' hu

theorem unpaid_three_six_no_remote_low (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hu : FiveUnpaid G y) : False := by
  classical
  have h := unpaid_both_common_no_outside_leg hc R hxw hxz hyz hz φ f g hf hu
  rw [unpaid_six_common_palette hc R φ hu] at h
  simp only [mem_insert,mem_singleton] at h
  rcases h with h | h
  · exact unpaid_common_arm_impossible hc R hxw hxz hyz hz φ f g hf h hu
  · exact unpaid_common_arm_impossible hc R.flip hxw hxz hyz hz φ f g hf h hu

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.unpaid_common_arm_link_y
#print axioms Main7A2.AuditSpecial.unpaid_common_arm_no_shared_y_missing
#print axioms Main7A2.AuditSpecial.unpaid_common_arm_impossible
#print axioms Main7A2.AuditSpecial.unpaid_three_six_no_remote_low
