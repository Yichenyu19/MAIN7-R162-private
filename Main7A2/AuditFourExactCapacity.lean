import Main7A2.AuditFourSixProjection
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def PrivateFourSlots (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) : Finset V :=
  (fullNeighbours G y).filter (fun w => (lowHits G w).card = 1)
def HalfFourSlots (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) : Finset V :=
  (fullNeighbours G y).filter (fun w => (lowHits G w).card = 2)

theorem four_full_low_card (hc : SevenCritical G)
    {y w : V} (hy : G.degree y = 4) (hw : w ∈ fullNeighbours G y) :
    1 ≤ (lowHits G w).card ∧ (lowHits G w).card ≤ 3 := by
  classical
  obtain ⟨e,h7⟩ := (mem_fullNeighbours G y w).1 hw
  have hm := (mem_lowHits G w y).2 ⟨e.symm,by omega⟩
  have hp := card_pos.mpr (show (lowHits G w).Nonempty from ⟨y,hm⟩)
  have hcap := full_lowHits_bound G hc h7 e.symm
  omega

theorem four_net_exact (hc : SevenCritical G)
    {y w : V} (hy : G.degree y = 4)
    (hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5) :
    clmzNet G y w =
      (if w ∈ fullNeighbours G y then (1:ℚ)/3 else 0) +
      (if w ∈ PrivateFourSlots G y then (2:ℚ)/3 else 0) +
      (if w ∈ HalfFourSlots G y then (1:ℚ)/6 else 0) := by
  classical
  unfold clmzNet
  rw [clmzSend_low_zero G (by omega : G.degree y ≤ 4),sub_zero]
  by_cases hw : w ∈ fullNeighbours G y
  · obtain ⟨e,h7⟩ := (mem_fullNeighbours G y w).1 hw
    rw [full_low_payment G hc h7 e.symm (.inl hy)]
    obtain ⟨hlo,hhi⟩ := four_full_low_card hc hy hw
    have hcases : (lowHits G w).card = 1 ∨ (lowHits G w).card = 2 ∨
        (lowHits G w).card = 3 := by omega
    rcases hcases with h | h | h <;> norm_num [PrivateFourSlots,HalfFourSlots,hw,h]
  · simp only [PrivateFourSlots,HalfFourSlots,mem_filter,hw,false_and,ite_false,add_zero]
    by_cases e : G.Adj y w
    · have hsum := critical_adj_degree_sum G hc e
      have hmax := hc.max_degree_le w
      have h5 := hn5 w e
      have h7 : G.degree w ≠ 7 := fun h => hw ((mem_fullNeighbours G y w).2 ⟨e,h⟩)
      have h6 : G.degree w = 6 := by omega
      norm_num [clmzSend,e.symm,h6,hy]
    · have e' : ¬ G.Adj w y := fun h => e h.symm
      simp [clmzSend,e']

/-- Exact integer receipt equation for quartics without five
neighbours: the sixfold credit is 2f+4p+h. -/
theorem four_weighted_capacity_identity (hc : SevenCritical G)
    {y : V} (hy : G.degree y = 4)
    (hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5) :
    clmzCharge G y = -2 + (fullNeighbours G y).card / (3:ℚ) +
      2*(PrivateFourSlots G y).card / (3:ℚ) + (HalfFourSlots G y).card / (6:ℚ) := by
  classical
  rw [clmzCharge_eq_net,hy]
  simp_rw [four_net_exact hc hy hn5,sum_add_distrib]
  have hsum (S : Finset V) (q : ℚ) :
      (∑ w, if w ∈ S then q else 0) = (S.card : ℚ)*q := by
    rw [← sum_filter]
    have he : univ.filter (fun w => w ∈ S) = S := by ext w; simp
    rw [he]
    simp [nsmul_eq_mul]
  rw [hsum,hsum,hsum]
  norm_num
  ring

theorem four_nonneg_iff_capacity (hc : SevenCritical G)
    {y : V} (hy : G.degree y = 4)
    (hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5) :
    0 ≤ clmzCharge G y ↔
      12 ≤ 2*(fullNeighbours G y).card + 4*(PrivateFourSlots G y).card +
        (HalfFourSlots G y).card := by
  rw [four_weighted_capacity_identity hc hy hn5]
  constructor
  · intro h
    have hq : (12:ℚ) ≤ 2*((fullNeighbours G y).card:ℚ) +
        4*((PrivateFourSlots G y).card:ℚ) + ((HalfFourSlots G y).card:ℚ) := by linarith
    exact_mod_cast hq
  · intro h
    have hq : (12:ℚ) ≤ 2*((fullNeighbours G y).card:ℚ) +
        4*((PrivateFourSlots G y).card:ℚ) + ((HalfFourSlots G y).card:ℚ) := by exact_mod_cast h
    linarith

/-- In an all-full quartic, a single private support suffices,
or every full support can pay at least one half. -/
theorem four_all_full_nonneg_of_private_or_unsaturated (hc : SevenCritical G)
    {y : V} (hy : G.degree y = 4)
    (hf : (fullNeighbours G y).card = 4)
    (hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5)
    (h : (PrivateFourSlots G y).Nonempty ∨
      ∀ w ∈ fullNeighbours G y, (lowHits G w).card ≤ 2) :
    0 ≤ clmzCharge G y := by
  classical
  apply (four_nonneg_iff_capacity hc hy hn5).2
  rcases h with hp | hcap
  · have hpos := card_pos.mpr hp
    omega
  have hU : PrivateFourSlots G y ∪ HalfFourSlots G y = fullNeighbours G y := by
    ext w
    constructor
    · intro hw
      rcases mem_union.mp hw with h | h <;> exact (mem_filter.mp h).1
    · intro hw
      have hlo := (four_full_low_card hc hy hw).1
      have hhi := hcap w hw
      have he : (lowHits G w).card = 1 ∨ (lowHits G w).card = 2 := by omega
      rcases he with he | he
      · exact mem_union_left _ (mem_filter.mpr ⟨hw,he⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw,he⟩)
  have hdis : Disjoint (PrivateFourSlots G y) (HalfFourSlots G y) := by
    apply disjoint_left.mpr
    intro w hw ht
    have h1 := (mem_filter.mp hw).2
    have h2 := (mem_filter.mp ht).2
    omega
  have hcount := congrArg Finset.card hU
  rw [card_union_of_disjoint hdis,hf] at hcount
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.four_full_low_card
#print axioms Main7A2.AuditSpecial.four_net_exact
#print axioms Main7A2.AuditSpecial.four_weighted_capacity_identity
#print axioms Main7A2.AuditSpecial.four_nonneg_iff_capacity
#print axioms Main7A2.AuditSpecial.four_all_full_nonneg_of_private_or_unsaturated
