import Main7A2.AuditR95TripleMarks
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r95_triple_other_four_zero (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p w q : V} (hp : G.degree p = 4) (hw : w ∈ fullNeighbours G p)
    (ht : 3 ≤ (lowHits G w).card) (hq : G.degree q = 4) (hn : p ≠ q) :
    clmzCharge G q = 0 := by
  classical
  obtain ⟨ha,_,hz⟩ := r94_triple_five_count hc hS hp hw ht
  have hσ : (∑ x ∈ FiveVertices G, clmzCharge G x) = 2/3 := by
    have hpoint (x : V) (hx : x ∈ FiveVertices G) : clmzCharge G x = (1/3:ℚ) :=
      (r94_triple_owner_equality hc hS hp hw ht (mem_filter.mp hx).2).2.1
    rw [sum_congr rfl hpoint]
    norm_num [ha,nsmul_eq_mul]
  have hP := r94_quartic_triple_charge hc hS hp hw ht
  have hnon := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have hsub : ({p,q}:Finset V) ⊆ degreeClass G 4 := by
    intro v hv
    rcases mem_insert.mp hv with hv | hv
    · subst v
      exact (mem_degreeClass G p 4).2 hp
    · rw [mem_singleton] at hv
      subst v
      exact (mem_degreeClass G q 4).2 hq
  have h := sum_le_sum_of_subset_of_nonneg (f := clmzCharge G) hsub (fun v _ _ => hnon v)
  rw [sum_pair hn] at h
  have hb := Main7A2.r43c_ordinary_joint_budget G hc hS
  rw [hσ,hz] at hb
  norm_num at hb
  linarith [hnon q]

theorem r95_triple_private_four_card (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p w : V} (hp : G.degree p = 4) (hw : w ∈ fullNeighbours G p)
    (ht : 3 ≤ (lowHits G w).card) : (PrivateQuarticSupports G).card = 3 := by
  classical
  have hf := r94_quartic_full_card hc hS hp
  have he : PrivateQuarticSupports G = (fullNeighbours G p).erase w := by
    ext v
    constructor
    · intro hv
      obtain ⟨_,hv7,q,hq,hL⟩ := mem_filter.mp hv
      have hqL : q ∈ lowHits G v := by rw [hL]; simp
      have e := ((mem_lowHits G v q).1 hqL).1
      have hvF : v ∈ fullNeighbours G q := (mem_fullNeighbours G q v).2 ⟨e.symm,hv7⟩
      have hvP : v ∈ PrivateFourSlots G q :=
        mem_filter.mpr ⟨hvF,by rw [hL,card_singleton]⟩
      have hqp : q = p := by
        by_contra hn
        have hz := r95_triple_other_four_zero hc hS hp hw ht hq (fun h => hn h.symm)
        have hm := r71_all_full_private_four_margin hc hS hq (r94_quartic_full_card hc hS hq) ⟨v,hvP⟩
        linarith
      subst q
      refine mem_erase.mpr ⟨?_,hvF⟩
      intro h
      rw [← h,hL,card_singleton] at ht
      omega
    · intro hv
      obtain ⟨hn,hvF⟩ := mem_erase.mp hv
      have hL := r39c_four_saturated_all_other_private hc hp hw ht v hvF hn
      exact mem_filter.mpr ⟨mem_univ _,((mem_fullNeighbours G p v).1 hvF).2,p,hp,hL⟩
  rw [he,card_erase_of_mem hw,hf]

/-- R66 widecore quartic-Q3, with no unproved double-six lemma.
The marked capacity gives the contradiction 12 ≤ 11. -/
theorem r95_quartic_Q3_closed (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p w : V} (hp : G.degree p = 4) (hw : w ∈ fullNeighbours G p) :
    (lowHits G w).card ≤ 2 := by
  by_contra hn
  have ht : 3 ≤ (lowHits G w).card := by omega
  obtain ⟨hb,hm⟩ := r95_triple_budget_zero hc hS hp hw ht
  obtain ⟨hj,hh⟩ := r95_triple_mark_incidence hc hS hp hw ht
  have hN := r95_triple_private_four_card hc hS hp hw ht
  have hg := (r94_triple_no_private_five_or_cubic hc hS hp hw ht).2
  have h := marked_three_general hc hS
  rw [hb,hm,card_singleton,hj,hh,hN,hg] at h
  norm_num at h

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r95_triple_other_four_zero
#print axioms Main7A2.AuditSpecial.MarkedBudget.r95_triple_private_four_card
#print axioms Main7A2.AuditSpecial.MarkedBudget.r95_quartic_Q3_closed
