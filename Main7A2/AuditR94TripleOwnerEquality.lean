import Main7A2.AuditR94QuarticTripleProfile
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The unique surviving quartic-triple configuration forces two
three-full owners, each with precisely one triple and no private five support. -/
theorem r94_triple_owner_equality (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p w x : V} (hp : G.degree p = 4) (hw : w ∈ fullNeighbours G p)
    (ht : 3 ≤ (lowHits G w).card) (hx : G.degree x = 5) :
    (fullNeighbours G x).card = 3 ∧
      clmzCharge G x = (1/3:ℚ) ∧ PNeighbours G x = ∅ := by
  classical
  obtain ⟨ha,he,hz⟩ := r94_triple_five_count hc hS hp hw ht
  have hxA : x ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,hx⟩
  obtain ⟨y,hy,hyne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x}:Finset V).card < (FiveVertices G).card by simp [ha])
  have hy5 := (mem_filter.mp hy).2
  have hxy : x ≠ y := by intro h; exact hyne (by simp [h])
  have hpx : p ≠ x := by intro h; rw [h,hx] at hp; omega
  have hpy : p ≠ y := by intro h; rw [h,hy5] at hp; omega
  have h4 := r94_quartic_triple_charge hc hS hp hw ht
  have hquarter := r94_five_quarter hc hS hy5
  have hn := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have hsum := sum_le_sum_of_subset_of_nonneg (f := clmzCharge G)
    (subset_univ ({p,x,y}:Finset V)) (fun v _ _ => hn v)
  rw [sum_insert (show p ∉ ({x,y}:Finset V) by simp [hpx,hpy]),sum_pair hxy] at hsum
  have htotal := pure_charge_total_le_two (G := G) hS
  have hupper : clmzCharge G x ≤ (5/12:ℚ) := by linarith
  have hn4 : ∀ v, G.Adj x v → G.degree v ≠ 4 :=
    fun v ev hv => r44c_no_tight45 G hc hS hv hx ev.symm
  have hn5 : ∀ v, G.Adj x v → G.degree v ≠ 5 :=
    fun v ev hv => r94_triple_fives_independent hc hS hp hw ht hx hv ev
  have hC := r67_C_empty_low_excess hc hS
  have hlevels := r68_independent_five_charge_levels hc hC hx hn4 hn5
  dsimp only at hlevels
  have hfge : 3 ≤ (fullNeighbours G x).card := by
    rcases hlevels with h | h | h
    · omega
    · omega
    · linarith [h.2]
  have hxL : x ∈ lowHits G w := by rw [he]; exact mem_insert_of_mem hxA
  have hw7 := ((mem_fullNeighbours G p w).1 hw).2
  have hwF : w ∈ fullNeighbours G x :=
    (mem_fullNeighbours G x w).2 ⟨((mem_lowHits G w x).1 hxL).1.symm,hw7⟩
  have hw3 : (lowHits G w).card = 3 := by
    have h := (four_full_low_card hc hp hw).2
    omega
  have hGood : GoodFiveSlots G x = (fullNeighbours G x).erase w := by
    ext v
    simp [GoodFiveSlots,hC]
    constructor
    · rintro ⟨hv,hv2⟩
      exact ⟨fun h => by rw [h,hw3] at hv2; omega,hv⟩
    · rintro ⟨hne,hv⟩
      refine ⟨hv,?_⟩
      by_contra h
      exact hne (r94_triple_unique_globally hc hS hp hw ht
        ((mem_fullNeighbours G x v).1 hv).2 (by omega))
  have hMid : MidFiveSlots G x = {w} := by
    ext v
    simp [MidFiveSlots,hC]
    constructor
    · rintro ⟨hv,hv3⟩
      exact r94_triple_unique_globally hc hS hp hw ht
        ((mem_fullNeighbours G x v).1 hv).2 (by omega)
    · rintro rfl
      exact ⟨hwF,hw3⟩
  have hI := r43c_ordinary_five_identity hc hS hx hn4
  rw [hGood,hMid,card_singleton,card_erase_of_mem hwF] at hI
  have hcard : (((fullNeighbours G x).card - 1:ℕ):ℚ) =
      ((fullNeighbours G x).card:ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hcard] at hI
  have hP : (0:ℚ) ≤ (PNeighbours G x).card := by positivity
  have hfU : ((fullNeighbours G x).card:ℚ) < 4 := by linarith
  have hfU' : (fullNeighbours G x).card < 4 := by exact_mod_cast hfU
  have hf : (fullNeighbours G x).card = 3 := by omega
  rw [hf] at hI
  norm_num at hI
  have hpU : ((PNeighbours G x).card:ℚ) < 1 := by linarith
  have hpU' : (PNeighbours G x).card < 1 := by exact_mod_cast hpU
  have hp0 : (PNeighbours G x).card = 0 := by omega
  rw [hp0] at hI
  exact ⟨hf,by linarith,card_eq_zero.mp hp0⟩

theorem r94_triple_no_private_five_or_cubic (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p w : V} (hp : G.degree p = 4) (hw : w ∈ fullNeighbours G p)
    (ht : 3 ≤ (lowHits G w).card) :
    ActualFiveReceivers G = ∅ ∧ (degreeClass G 3).card = 0 := by
  classical
  have hP : ActualFiveReceivers G = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨_,_,x,hx,hL⟩ := mem_filter.mp hv
    have hxL : x ∈ lowHits G v := by rw [hL]; simp
    have e := ((mem_lowHits G v x).1 hxL).1
    have hm : v ∈ PNeighbours G x := mem_filter.mpr ⟨hv,e.symm⟩
    rw [(r94_triple_owner_equality hc hS hp hw ht hx).2.2] at hm
    simp at hm
  have hz := (r94_triple_five_count hc hS hp hw ht).2.2
  have h := Main7A2.r43c_ordinary_cubic_receiver_budget G hc hS
  rw [hP,card_empty,hz] at h
  exact ⟨hP,by omega⟩

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r94_triple_owner_equality
#print axioms Main7A2.AuditSpecial.r94_triple_no_private_five_or_cubic
