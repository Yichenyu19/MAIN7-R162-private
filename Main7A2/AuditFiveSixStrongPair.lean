import Main7A2.AuditFiveSixThreeSixPayment
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every retained strong leg is locked to the five root against
each of its missing colours. No assumption on the leaf's vacancy. -/
theorem five_six_strong_leg_link_y (hc : SevenCritical G)
    {x y w z : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) {p : Fin 7} (hp : φ.Missing y p) :
    (φ.twoColour p (φ.colour g)).Reachable z y := by
  classical
  by_contra hsep
  let a := φ.colour g
  have ha := five_six_strong_arm_common hc e hx hy hxw hxz hyz hz φ f g hf
  let ψ := φ.kempeSwap p a z
  have hR := common_outside_swap_preserve hc e φ ha (.inr rfl) hp hsep
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable p a f hsep]
    exact hf
  have hzw : (φ.twoColour p a).Reachable z w :=
    (show (φ.twoColour p a).Adj z w from ⟨g.symm,.inr (φ.symmetric g.symm)⟩).reachable
  have hg' : ψ.colour g = p := by
    rw [φ.kempeSwap_colour_of_reachable p a g hzw]
    exact Equiv.swap_apply_right p a
  have h := five_six_strong_arm_common hc e hx hy hxw hxz hyz hz ψ f g hf'
  rw [hR,hg'] at h
  exact (mem_filter.mp h).2.2 hp

/-- Two different endpoints of retained strong legs of the same
colour cannot both miss a colour missing at the five root. -/
theorem five_six_strong_pair_no_shared_y (hc : SevenCritical G)
    {x y w u z t : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxu : x ≠ u) (hxz : x ≠ z) (hxt : x ≠ t)
    (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t)
    (hz : G.degree z ≤ 4) (ht : G.degree t ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (l : (FanRoot G x y).Adj u t)
    (hf : φ.colour f ∉ commonPresent φ) (hj : φ.colour j ∉ commonPresent φ)
    (hgl : φ.colour g = φ.colour l) {p : Fin 7}
    (hp : φ.Missing y p) (hpz : φ.Missing z p) (hpt : φ.Missing t p) : False := by
  classical
  have ha := five_six_strong_arm_common hc e hx hy hxw hxz hyz hz φ f g hf
  have hzL := five_six_strong_leg_link_y hc e hx hy hxw hxz hyz hz φ f g hf hp
  have htL := five_six_strong_leg_link_y hc e hx hy hxu hxt hyt ht φ j l hj hp
  rw [← hgl] at htL
  exact φ.three_kempe_ends_separate hyz hyt hzt
    (NearOrbit.endpoint_of_missing_present φ hp (mem_filter.mp ha).2.2)
    (NearOrbit.endpoint_of_missing_present φ hpz (fun h => h g.symm (φ.symmetric g.symm)))
    (NearOrbit.endpoint_of_missing_present φ hpt (fun h => h l.symm ((φ.symmetric l.symm).trans hgl.symm)))
    hzL.symm htL.symm

/-- The root-to-root swap transports any shared outside vacancy
to the five-root missing palette without changing the common legs. -/
theorem five_six_strong_pair_no_shared_outside (hc : SevenCritical G)
    {x y w u z t : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxu : x ≠ u) (hxz : x ≠ z) (hxt : x ≠ t)
    (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t)
    (hz : G.degree z ≤ 4) (ht : G.degree t ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (l : (FanRoot G x y).Adj u t)
    (hf : φ.colour f ∉ commonPresent φ) (hj : φ.colour j ∉ commonPresent φ)
    (hgl : φ.colour g = φ.colour l) {m : Fin 7}
    (hm : m ∉ commonPresent φ) (hmz : φ.Missing z m) (hmt : φ.Missing t m) : False := by
  classical
  by_cases hmy : φ.Missing y m
  · exact five_six_strong_pair_no_shared_y hc e hx hy hxw hxu hxz hxt hyz hyt hzt
      hz ht φ f g j l hf hj hgl hmy hmz hmt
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
  obtain ⟨hst,_⟩ := five_six_exterior_outside_swap hc e φ hxt.symm hyt.symm
    hmx hpy (.inl hmt)
  let ψ := φ.kempeSwap m p x
  have hf' := outside_swap_keeps_outside hc e φ x hm hpout f hf
  have hj' := outside_swap_keeps_outside hc e φ x hm hpout j hj
  have hgR := five_six_strong_arm_common hc e hx hy hxw hxz hyz hz φ f g hf
  have hlR : φ.colour l ∈ commonPresent φ := hgl ▸ hgR
  have hg' := outside_swap_common_edge_fixed hc e φ hmx hpy x g hgR
  have hl' := outside_swap_common_edge_fixed hc e φ hmx hpy x l hlR
  have hmy' : ψ.Missing y m :=
    (φ.missing_kempeSwap m p m x y hroot).2
      (by rw [Equiv.swap_apply_left]; exact hpy)
  have hmz' : ψ.Missing z m :=
    (φ.missing_kempeSwap_of_not_reachable m p m x z (fun h => hsz h.symm)).2 hmz
  have hmt' : ψ.Missing t m :=
    (φ.missing_kempeSwap_of_not_reachable m p m x t (fun h => hst h.symm)).2 hmt
  exact five_six_strong_pair_no_shared_y hc e hx hy hxw hxu hxz hxt hyz hyt hzt
    hz ht ψ f g j l hf' hj' (hg'.trans (hgl.trans hl'.symm)) hmy' hmz' hmt'

/-- Same-colour retained strong arms obey a physical degree-sum
lower bound. In particular two cubics cannot use the same colour. -/
theorem five_six_strong_pair_degree_sum (hc : SevenCritical G)
    {x y w u z t : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxu : x ≠ u) (hxz : x ≠ z) (hxt : x ≠ t)
    (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t)
    (hz : G.degree z ≤ 4) (ht : G.degree t ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (l : (FanRoot G x y).Adj u t)
    (hf : φ.colour f ∉ commonPresent φ) (hj : φ.colour j ∉ commonPresent φ)
    (hgl : φ.colour g = φ.colour l) : 7 ≤ G.degree z + G.degree t := by
  classical
  let K := (univ : Finset (Fin 7)) \ commonPresent φ
  let A := φ.retainedMissing univ z
  let B := φ.retainedMissing univ t
  have hR := commonPresent_card hc e φ
  rw [hx,hy] at hR
  have hK : K.card = 5 := by
    dsimp [K]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have hgR := five_six_strong_arm_common hc e hx hy hxw hxz hyz hz φ f g hf
  have hA := φ.degree_add_fanMissing e z
  have hB := φ.degree_add_fanMissing e t
  simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hA
  simp only [hxt.symm,hyt.symm,or_self,ite_false,Nat.add_zero] at hB
  change G.degree z + A.card = 7 at hA
  change G.degree t + B.card = 7 at hB
  have hAsub : A ⊆ K ∪ (commonPresent φ).erase (φ.colour g) := by
    intro c hc'
    by_cases h : c ∈ commonPresent φ
    · exact mem_union_right _ (mem_erase.mpr ⟨fun he =>
        (mem_filter.mp hc').2 g.symm ((φ.symmetric g.symm).trans he.symm),h⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  have hBsub : B ⊆ K ∪ (commonPresent φ).erase (φ.colour g) := by
    intro c hc'
    by_cases h : c ∈ commonPresent φ
    · exact mem_union_right _ (mem_erase.mpr ⟨fun he =>
        (mem_filter.mp hc').2 l.symm ((φ.symmetric l.symm).trans (hgl.symm.trans he.symm)),h⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  let C := (commonPresent φ).erase (φ.colour g)
  have hC : C.card = 1 := by
    dsimp [C]
    rw [card_erase_of_mem hgR]
    omega
  have hAc : A ⊆ (A ∩ K) ∪ C := by
    intro c hc'
    rcases mem_union.mp (hAsub hc') with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hc',h⟩)
    · exact mem_union_right _ h
  have hBc : B ⊆ (B ∩ K) ∪ C := by
    intro c hc'
    rcases mem_union.mp (hBsub hc') with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hc',h⟩)
    · exact mem_union_right _ h
  have hdis : Disjoint (A ∩ K) (B ∩ K) := by
    apply disjoint_left.mpr
    intro c ha hb
    exact five_six_strong_pair_no_shared_outside hc e hx hy hxw hxu hxz hxt hyz hyt hzt
      hz ht φ f g j l hf hj hgl (mem_sdiff.mp (mem_inter.mp ha).2).2
      (mem_filter.mp (mem_inter.mp ha).1).2 (mem_filter.mp (mem_inter.mp hb).1).2
  have hsub : (A ∩ K) ∪ (B ∩ K) ⊆ K := by
    intro c h
    rcases mem_union.mp h with h | h <;> exact (mem_inter.mp h).2
  have hsum := card_le_card hsub
  rw [card_union_of_disjoint hdis,hK] at hsum
  have ha := card_le_card hAc
  have hb := card_le_card hBc
  have hca := card_union_le (A ∩ K) C
  have hcb := card_union_le (B ∩ K) C
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_strong_leg_link_y
#print axioms Main7A2.AuditSpecial.five_six_strong_pair_no_shared_y
#print axioms Main7A2.AuditSpecial.five_six_strong_pair_no_shared_outside
#print axioms Main7A2.AuditSpecial.five_six_strong_pair_degree_sum
