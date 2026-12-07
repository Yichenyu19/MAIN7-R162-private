import Main7A2.AuditFiveSixArmLink
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem five_six_retained_arm_missing_subset (hc : SevenCritical G)
    {x y w z : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ)
    {m : Fin 7} (hm : φ.Missing z m) : m ∈ commonPresent φ := by
  classical
  let K := univ \ commonPresent φ
  let H := φ.rootedRetention K
  have hc' := commonPresent_card hc e φ
  have hk : K.card = 5 := by
    dsimp [K]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have hH : H.degree z = 5 := five_six_double_arm_full hc e hx hy hxw hxz hyz φ f g hf hg
  have hcount := φ.degree_rootedRetention_add_missing K e z
  simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hcount
  change H.degree z + (φ.retainedMissing K z).card = K.card at hcount
  by_contra hn
  have hmK : m ∈ φ.retainedMissing K z :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,hm⟩
  have hp := card_pos.mpr (show (φ.retainedMissing K z).Nonempty from ⟨m,hmK⟩)
  omega

/-- One retained six stem is already enough to prohibit every
fully retained remote low arm, not just the double-six case. -/
theorem five_six_one_retained_six_no_double_arm (hc : SevenCritical G)
    {x y w z s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (hs : G.degree s = 6) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (l : (FanRoot G x y).Adj y s)
    (hf : φ.colour f ∉ commonPresent φ) (hl : φ.colour l ∉ commonPresent φ) :
    φ.colour g ∈ commonPresent φ := by
  classical
  by_contra hg
  have hz5 : G.degree z = 5 := by
    have h := five_six_double_arm_full hc e hx hy hxw hxz hyz φ f g hf hg
    have hle := SimpleGraph.degree_le_of_le
      (common_retained_le e φ (univ \ commonPresent φ)) (v := z)
    omega
  obtain ⟨γ,hγ⟩ := six_missing_singleton e hs hsx l.ne.symm φ
  have hsg : φ.Missing s γ := by
    have h : γ ∈ φ.retainedMissing univ s := by rw [hγ]; simp
    exact (mem_filter.mp h).2
  have hγR := five_six_retained_six_missing hc e hx hy hs hsx φ l hl hsg
  have hzg := five_six_five_arm_missing_common hc e hx hy hxw hxz hyz hz5 φ f g hf hg γ hγR
  have hcard := φ.degree_add_fanMissing e y
  simp only [hy,or_true,ite_true] at hcard
  obtain ⟨m,hm,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({φ.colour g} : Finset (Fin 7)).card < (φ.retainedMissing univ y).card by simp; omega)
  have hmy := (mem_filter.mp hm).2
  have hgm : φ.colour g ≠ m := fun h => hn (by simp [h])
  have hmout : m ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hmy
  have hzm : ¬ φ.Missing z m := fun h => hmout
    (five_six_retained_arm_missing_subset hc e hx hy hxw hxz hyz φ f g hf hg h)
  have hsm : ¬ φ.Missing s m := fun h => hmout
    (five_six_retained_six_missing hc e hx hy hs hsx φ l hl h)
  have hzL := five_six_retained_arm_link hc e hx hy hxw hxz hyz hz5 φ f g hf hg
    hγR (hmy f) hgm (.inr rfl) hmy hzm
  have hsL := five_six_retained_six_link hc e hx hy hs hsx φ l hl γ m hsg hmout
    (hmy l) (.inr rfl) hmy
  have hsz : s ≠ z := by intro h; rw [h,hz5] at hs; omega
  exact φ.three_kempe_ends_separate l.ne hyz hsz
    (NearOrbit.endpoint_of_missing_present φ hmy (mem_filter.mp hγR).2.2)
    (NearOrbit.endpoint_of_present_missing φ hsm hsg)
    (NearOrbit.endpoint_of_present_missing φ hzm hzg) hsL.symm hzL.symm

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_retained_arm_missing_subset
#print axioms Main7A2.AuditSpecial.five_six_one_retained_six_no_double_arm
