import Main7A2.Lean1R143CoverageRedistribution
import Main7A2.AuditR106ClosedBlockProfiles

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000

namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem coverage_share_full_row (B : Finset V) {y : V} (hy : y ∈ B) :
    CoverageShare (G:=G) B y =
      (∑ q ∈ fullNeighbours G y, FiveCredit G q /
        (CoverageCount (G:=G) B q : ℚ)) - 1 := by
  classical
  unfold CoverageShare
  rw [← sum_filter]
  have he : (CoverageSupport (G:=G) B).filter (fun q => G.Adj y q) = fullNeighbours G y := by
    ext q
    constructor
    · intro h
      exact (mem_fullNeighbours G y q).2
        ⟨(mem_filter.mp h).2, (mem_degreeClass G q 7).1
          (mem_filter.mp (mem_filter.mp h).1).1⟩
    · intro h
      obtain ⟨e,d⟩ := (mem_fullNeighbours G y q).1 h
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨(mem_degreeClass G q 7).2 d,card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,e⟩⟩⟩,e⟩
  rw [he]

theorem saturated_row_credit_one (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y q : V} (dy : G.degree y = 5) (hq : q ∈ fullNeighbours G y)
    (hs : 4 ≤ (lowHits G q).card) : FiveCredit G q = 1 := by
  classical
  obtain ⟨ey,dq⟩ := (mem_fullNeighbours G y q).1 hq
  have hzero : neighboursIn G (Low G) q = 0 := by
    rw [r35c_neighboursIn_card]
    have he : (Low G).filter (G.Adj q) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have dzle := (mem_filter.mp (mem_filter.mp hz).1).2
      have ez := (mem_filter.mp hz).2
      have dzmin := r68_ordinary_min_degree hc hS z
      by_cases dz3 : G.degree z = 3
      · have h := r68_cubic_neighbour_private hc hS dz3 ez.symm
        rw [h,card_singleton] at hs
        omega
      · have dz4 : G.degree z = 4 := by omega
        have h := r95_quartic_Q3_closed hc hS dz4
          ((mem_fullNeighbours G z q).2 ⟨ez.symm,dq⟩)
        omega
    rw [he,card_empty]
    norm_num
  have hh := lowHits_split (G:=G) q
  have he : ((lowHits G q).card:ℚ) = (neighboursIn G (FiveVertices G) q:ℚ) := by
    exact_mod_cast (show ((lowHits G q).card:ℤ) = neighboursIn G (FiveVertices G) q by omega)
  have hp : (0:ℚ) < ((lowHits G q).card:ℚ) := by exact_mod_cast (show 0 < (lowHits G q).card by omega)
  unfold FiveCredit
  rw [← he]
  exact div_self (ne_of_gt hp)

/-- Four isolated owners cannot have physical surplus at most one.
Closure is derived at equality, rather than assumed. -/
theorem coverage_four_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hn45 : ∀ x y, G.degree x = 5 → G.degree y = 4 → ¬ G.Adj x y)
    {B : Finset V} (hB : B ⊆ IsolatedFiveOwners (G:=G)) (h4 : B.card = 4)
    (hbad : CoverageSurplus (G:=G) B ≤ 1) : False := by
  classical
  have hB5 : B ⊆ FiveVertices G := fun y hy => isolatedFiveOwners_subset (G:=G) (hB hy)
  have hquarter (y : V) (hy : y ∈ B) : (1/4:ℚ) ≤ CoverageShare (G:=G) B y :=
    (r94_five_quarter hc hS (mem_filter.mp (hB5 hy)).2).trans
      (coverage_share_ge_charge hc hS hn45 hB5 hy)
  have hsum := coverage_total_identity (G:=G) B
  have hshare (y : V) (hy : y ∈ B) : CoverageShare (G:=G) B y = 1/4 := by
    have hrest := sum_le_sum (s := B.erase y)
      (fun a ha => hquarter a (mem_erase.mp ha).2)
    simp only [sum_const,nsmul_eq_mul] at hrest
    rw [card_erase_of_mem hy,h4] at hrest
    norm_num at hrest
    have hdecomp := sum_erase_add B (CoverageShare (G:=G) B) hy
    linarith [hquarter y hy]
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by omega)
  have dy := (mem_filter.mp (hB5 hy)).2
  have hiso := (mem_filter.mp (hB hy)).2
  have hcharge : clmzCharge G y = 1/4 := by
    linarith [r94_five_quarter hc hS dy,coverage_share_ge_charge hc hS hn45 hB5 hy,hshare y hy]
  obtain ⟨hf,hs⟩ := r106_quarter_support_saturated hc hS dy hiso hcharge
  let Y := fullNeighbours G y
  have hc1 (q : V) (hq : q ∈ Y) : FiveCredit G q = 1 :=
    saturated_row_credit_one hc hS dy hq (hs q hq)
  have hcnt (q : V) (hq : q ∈ Y) :
      0 < CoverageCount (G:=G) B q ∧ CoverageCount (G:=G) B q ≤ 4 := by
    exact ⟨card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,((mem_fullNeighbours G y q).1 hq).1⟩⟩,
      h4 ▸ card_le_card (filter_subset (fun z => G.Adj z q) B)⟩
  have hterm (q : V) (hq : q ∈ Y) :
      (1/4:ℚ) ≤ FiveCredit G q / (CoverageCount (G:=G) B q:ℚ) := by
    have hp : (0:ℚ) < (CoverageCount (G:=G) B q:ℚ) := by exact_mod_cast (hcnt q hq).1
    have hm : (CoverageCount (G:=G) B q:ℚ) ≤ 4 := by exact_mod_cast (hcnt q hq).2
    rw [hc1 q hq]
    apply (le_div_iff₀ hp).2
    linarith
  have hrow := coverage_share_full_row (G:=G) B hy
  change CoverageShare (G:=G) B y = (∑ q ∈ Y, FiveCredit G q / (CoverageCount (G:=G) B q:ℚ)) - 1 at hrow
  have hY4 (q : V) (hq : q ∈ Y) : CoverageCount (G:=G) B q = 4 := by
    have hrest := sum_le_sum (s := Y.erase q) (fun a ha => hterm a (mem_erase.mp ha).2)
    simp only [sum_const,nsmul_eq_mul] at hrest
    have hYcard : Y.card = 5 := hf
    rw [card_erase_of_mem hq,hYcard] at hrest
    norm_num at hrest
    have hdecomp := sum_erase_add Y (fun a => FiveCredit G a / (CoverageCount (G:=G) B a:ℚ)) hq
    have he : FiveCredit G q / (CoverageCount (G:=G) B q:ℚ) = 1/4 := by
      linarith [hterm q hq,hshare y hy]
    rw [hc1 q hq] at he
    have hp : (0:ℚ) < (CoverageCount (G:=G) B q:ℚ) := by exact_mod_cast (hcnt q hq).1
    have hh := (div_eq_iff (ne_of_gt hp)).1 he
    have hn : (CoverageCount (G:=G) B q:ℚ) = 4 := by linarith
    exact_mod_cast hn
  have hY : Y ⊆ degreeClass G 7 := fun w hw => (mem_degreeClass G w 7).2 ((mem_fullNeighbours G y w).1 hw).2
  have hA : B ⊆ degreeClass G 5 := fun a ha => (mem_degreeClass G a 5).2 (mem_filter.mp (hB5 ha)).2
  apply r56c_no_K45 hc B hA Y hY h4 hf
  intro a ha q hq
  have he : B.filter (fun z => G.Adj z q) = B :=
    eq_of_subset_of_card_le (filter_subset _ _) (by
      change B.card ≤ CoverageCount (G:=G) B q
      rw [h4,hY4 q hq])
  have hm : a ∈ B.filter (fun z => G.Adj z q) := he.symm ▸ ha
  exact (mem_filter.mp hm).2

theorem coverage_four_ge_three_halves (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hn45 : ∀ x y, G.degree x = 5 → G.degree y = 4 → ¬ G.Adj x y)
    {B : Finset V} (hB : B ⊆ IsolatedFiveOwners (G:=G)) (h4 : B.card = 4) :
    (3/2:ℚ) ≤ CoverageSurplus (G:=G) B := by
  obtain ⟨n,hn⟩ := coverage_surplus_twice_integer hc hS
    (fun y hy => isolatedFiveOwners_subset (G:=G) (hB hy))
  have hgt : 1 < CoverageSurplus (G:=G) B := lt_of_not_ge
    (coverage_four_impossible hc hS hn45 hB h4)
  have hq : (2:ℚ) < (n:ℚ) := by linarith
  have hz : (2:ℤ) < n := by exact_mod_cast hq
  have h3 : (3:ℤ) ≤ n := by omega
  have h3q : (3:ℚ) ≤ (n:ℚ) := by exact_mod_cast h3
  linarith

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.coverage_share_full_row
#print axioms Main7A2.Lean1R143.saturated_row_credit_one
#print axioms Main7A2.Lean1R143.coverage_four_impossible
#print axioms Main7A2.Lean1R143.coverage_four_ge_three_halves
