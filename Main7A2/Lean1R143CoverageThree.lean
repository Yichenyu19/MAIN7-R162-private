import Main7A2.Lean1R143CoverageTwo

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000

namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- For a double-six owner, a support covering the entire three-owner
set forces every other support to be private relative to that set. -/
theorem coverage_other_count_one (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hpair : CoverageDoubleSixBound G)
    {B : Finset V} (hB : B ⊆ IsolatedFiveOwners (G:=G)) {y q t : V}
    (hy : y ∈ B) (hy6 : 2 ≤ ((G.neighborFinset y).filter (fun a => G.degree a = 6)).card)
    (hq : q ∈ fullNeighbours G y) (ht : t ∈ fullNeighbours G y)
    (hqt : q ≠ t) (hAll : CoverageCount (G:=G) B q = B.card) :
    CoverageCount (G:=G) B t = 1 := by
  classical
  have hp := (coverage_count_pos_le (G:=G) B hy ht).1
  by_contra hn
  have hlt : ({y}:Finset V).card < (B.filter (fun a => G.Adj a t)).card := by
    change ({y}:Finset V).card < CoverageCount (G:=G) B t
    rw [card_singleton]
    omega
  obtain ⟨z,hz,hzy⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hzB := (mem_filter.mp hz).1
  have ezt := (mem_filter.mp hz).2
  have ezq := coverage_count_eq_card_all B hAll z hzB
  have dy := (mem_filter.mp (isolatedFiveOwners_subset (G:=G) (hB hy))).2
  have dz := (mem_filter.mp (isolatedFiveOwners_subset (G:=G) (hB hzB))).2
  have hzy' : z ≠ y := fun h => hzy (by simp [h])
  have hind : ¬ G.Adj y z := fun e => (mem_filter.mp (hB hy)).2 z e dz
  have hsub : ({q,t}:Finset V) ⊆ (fullNeighbours G y).filter (G.Adj z) := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact mem_filter.mpr ⟨hq,ezq⟩
    · exact mem_filter.mpr ⟨ht,ezt⟩
  have hcard := card_le_card hsub
  rw [card_pair hqt] at hcard
  have hlim := hpair y z dy dz hzy'.symm hind hy6
  omega

/-- Three-support owners have at least half a unit of redistributed
surplus, using only the explicitly supplied double-six pair bound. -/
theorem coverage_three_full_margin (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hn45 : ∀ x y, G.degree x = 5 → G.degree y = 4 → ¬ G.Adj x y)
    (hpair : CoverageDoubleSixBound G)
    {B : Finset V} (hB : B ⊆ IsolatedFiveOwners (G:=G)) (h3 : B.card = 3)
    {y : V} (hy : y ∈ B) (hf : (fullNeighbours G y).card = 3) :
    (1/2:ℚ) ≤ CoverageShare (G:=G) B y := by
  classical
  let F := fullNeighbours G y
  let D := F.filter (fun q => FiveCredit G q = 1/2)
  have hB5 : B ⊆ FiveVertices G := fun a ha => isolatedFiveOwners_subset (G:=G) (hB ha)
  have dy := (mem_filter.mp (hB5 hy)).2
  have hiso := (mem_filter.mp (hB hy)).2
  have hn4 : ∀ a, G.Adj y a → G.degree a ≠ 4 := fun a e h => hn45 y a dy h e
  have hpart := r68_five_six_full_partition hc dy hn4 hiso
  have hy6 : 2 ≤ ((G.neighborFinset y).filter (fun a => G.degree a = 6)).card := by omega
  have hD := coverage_three_full_mixed_le_one hc hS dy hiso hf
  change D.card ≤ 1 at hD
  have hF : F.card = 3 := hf
  by_cases htri : ∃ q ∈ F, 3 ≤ CoverageCount (G:=G) B q
  · obtain ⟨q,hq,hq3⟩ := htri
    have hcap := (coverage_count_pos_le (G:=G) B hy hq).2
    have hAll : CoverageCount (G:=G) B q = B.card := by omega
    let A := F.erase q
    have hA : A.card = 2 := by dsimp [A]; rw [card_erase_of_mem hq,hF]
    obtain ⟨p,hp,hpD⟩ := exists_mem_notMem_of_card_lt_card
      (show D.card < A.card by omega)
    have hcount (t : V) (ht : t ∈ A) : CoverageCount (G:=G) B t = 1 :=
      coverage_other_count_one hc hS hpair hB hy hy6 hq (mem_erase.mp ht).2
        (mem_erase.mp ht).1.symm hAll
    have hpF := (mem_erase.mp hp).2
    have hpure : FiveCredit G p = 1 := by
      rcases coverage_row_credit_cases hc hS hB5 hy hpF with h|h
      · exact h
      · exact False.elim (hpD (mem_filter.mpr ⟨hpF,h.1⟩))
    have hpayp : CoveragePay (G:=G) B p = 1 := by
      unfold CoveragePay
      rw [hpure,hcount p hp]
      norm_num
    have hpayrest (t : V) (ht : t ∈ A.erase p) : (1/2:ℚ) ≤ CoveragePay (G:=G) B t := by
      have htA := (mem_erase.mp ht).2
      have htF := (mem_erase.mp htA).2
      have hcap' : CoverageCount (G:=G) B t ≤ 2 := by rw [hcount t htA]; decide
      simpa using coverage_pay_ge_inv hc hS hB5 hy htF 2 (by decide) hcap'
    have hsumrest := sum_le_sum (s := A.erase p) hpayrest
    simp only [sum_const,nsmul_eq_mul] at hsumrest
    rw [card_erase_of_mem hp,hA] at hsumrest
    norm_num at hsumrest
    have hsumA := sum_erase_add A (CoveragePay (G:=G) B) hp
    have hsumF := sum_erase_add F (CoveragePay (G:=G) B) hq
    change (∑ t ∈ A, CoveragePay (G:=G) B t) + CoveragePay (G:=G) B q =
      ∑ t ∈ F, CoveragePay (G:=G) B t at hsumF
    have hqcap : CoverageCount (G:=G) B q ≤ 3 := by omega
    have hpayq : (1/3:ℚ) ≤ CoveragePay (G:=G) B q := by
      simpa using coverage_pay_ge_inv hc hS hB5 hy hq 3 (by decide) hqcap
    have hrow := coverage_share_full_row (G:=G) B hy
    change CoverageShare (G:=G) B y = (∑ t ∈ F, CoveragePay (G:=G) B t) - 1 at hrow
    linarith
  · have hterm (q : V) (hq : q ∈ F) : (1/2:ℚ) ≤ CoveragePay (G:=G) B q := by
      have hcap : CoverageCount (G:=G) B q ≤ 2 := by
        by_contra hh
        exact htri ⟨q,hq,by omega⟩
      simpa using coverage_pay_ge_inv hc hS hB5 hy hq 2 (by decide) hcap
    have h := coverage_share_ge_row B hy (1/2) hterm
    rw [hf] at h
    norm_num at h
    exact h

theorem coverage_three_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hn45 : ∀ x y, G.degree x = 5 → G.degree y = 4 → ¬ G.Adj x y)
    (hpair : CoverageDoubleSixBound G)
    {B : Finset V} (hB : B ⊆ IsolatedFiveOwners (G:=G)) (h3 : B.card = 3)
    (hbad : CoverageSurplus (G:=G) B ≤ 1) : False := by
  classical
  have hB5 : B ⊆ FiveVertices G := fun a ha => isolatedFiveOwners_subset (G:=G) (hB ha)
  have hterm (y : V) (hy : y ∈ B) (q : V) (hq : q ∈ fullNeighbours G y) :
      (1/3:ℚ) ≤ CoveragePay (G:=G) B q := by
    have hcap := (coverage_count_pos_le (G:=G) B hy hq).2
    rw [h3] at hcap
    simpa using coverage_pay_ge_inv hc hS hB5 hy hq 3 (by decide) hcap
  have hbase (y : V) (hy : y ∈ B) : (1/3:ℚ) ≤ CoverageShare (G:=G) B y := by
    have hf := five_full_count_ge_two_R41 hc (mem_filter.mp (hB5 hy)).2
    by_cases h2 : (fullNeighbours G y).card = 2
    · linarith [coverage_isolated_two_full_ge_one hc hS hn45 hB hy h2]
    by_cases h' : (fullNeighbours G y).card = 3
    · linarith [coverage_three_full_margin hc hS hn45 hpair hB h3 hy h']
    have hq : (4:ℚ) ≤ ((fullNeighbours G y).card:ℚ) := by exact_mod_cast (show 4 ≤ (fullNeighbours G y).card by omega)
    linarith [coverage_share_ge_row B hy (1/3) (hterm y hy)]
  have hsum := coverage_total_identity (G:=G) B
  have heq (y : V) (hy : y ∈ B) : CoverageShare (G:=G) B y = 1/3 := by
    have hr := sum_le_sum (s := B.erase y) (fun a ha => hbase a (mem_erase.mp ha).2)
    simp only [sum_const,nsmul_eq_mul] at hr
    rw [card_erase_of_mem hy,h3] at hr
    norm_num at hr
    have hh := sum_erase_add B (CoverageShare (G:=G) B) hy
    linarith [hbase y hy]
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨z,hz,hzy⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y}:Finset V).card < B.card by simp [h3])
  have hzy' : z ≠ y := fun h => hzy (by simp [h])
  have dy := (mem_filter.mp (hB5 hy)).2
  have dz := (mem_filter.mp (hB5 hz)).2
  have hiso := (mem_filter.mp (hB hy)).2
  have hn4 : ∀ a, G.Adj y a → G.degree a ≠ 4 := fun a e h => hn45 y a dy h e
  have hflo := five_full_count_ge_two_R41 hc dy
  have hfhi : (fullNeighbours G y).card ≤ 4 := by
    have hh := coverage_share_ge_row B hy (1/3) (hterm y hy)
    rw [heq y hy] at hh
    have hq : ((fullNeighbours G y).card:ℚ) ≤ 4 := by linarith
    exact_mod_cast hq
  have hf : (fullNeighbours G y).card = 4 := by
    by_contra hh
    have hf' : (fullNeighbours G y).card = 2 ∨ (fullNeighbours G y).card = 3 := by omega
    rcases hf' with h|h
    · linarith [coverage_isolated_two_full_ge_one hc hS hn45 hB hy h,heq y hy]
    · linarith [coverage_three_full_margin hc hS hn45 hpair hB h3 hy h,heq y hy]
  have hsub : fullNeighbours G y ⊆ (fullNeighbours G y).filter (G.Adj z) := by
    intro q hq
    have hpay := coverage_row_eq_of_share B hy hq (1/3) (hterm y hy) (by
      rw [hf,heq y hy]; norm_num)
    have hcredit : FiveCredit G q = 1 := by
      rcases coverage_row_credit_cases hc hS hB5 hy hq with h|⟨h,hc1⟩
      · exact h
      · unfold CoveragePay at hpay
        rw [h,hc1] at hpay
        norm_num at hpay
    unfold CoveragePay at hpay
    rw [hcredit] at hpay
    have hp : (0:ℚ) < (CoverageCount (G:=G) B q:ℚ) := by
      exact_mod_cast (coverage_count_pos_le (G:=G) B hy hq).1
    have hh := (div_eq_iff (ne_of_gt hp)).1 hpay
    have hn : (CoverageCount (G:=G) B q:ℚ) = 3 := by linarith
    have hn' : CoverageCount (G:=G) B q = B.card := by rw [h3]; exact_mod_cast hn
    exact mem_filter.mpr ⟨hq,coverage_count_eq_card_all B hn' z hz⟩
  have hcard := card_le_card hsub
  have hpart := r68_five_six_full_partition hc dy hn4 hiso
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < ((G.neighborFinset y).filter (fun a => G.degree a = 6)).card by omega)
  obtain ⟨e,ds⟩ := mem_filter.mp hs
  have eys := (G.mem_neighborFinset y s).1 e
  have hzs : z ≠ s := by intro h; rw [← h,dz] at ds; omega
  have hind : ¬ G.Adj y z := fun e' => hiso z e' dz
  have hlim := ProtectedRouting.three_high_common_bound hc hS eys dy ds hzy' hzs hind (by omega : G.degree z ≤ 5)
  omega

theorem coverage_surplus_ge_three_halves_of_two_isolated
    (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hn45 : ∀ x y, G.degree x = 5 → G.degree y = 4 → ¬ G.Adj x y)
    (hpair : CoverageDoubleSixBound G)
    {B : Finset V} (hB : B ⊆ IsolatedFiveOwners (G:=G)) (hcard : 2 ≤ B.card) :
    (3/2:ℚ) ≤ CoverageSurplus (G:=G) B := by
  by_cases h5 : 5 ≤ B.card
  · exact coverage_surplus_ge_three_halves_of_five_isolated hc hS hn45 hB h5
  by_cases h4 : B.card = 4
  · exact coverage_four_ge_three_halves hc hS hn45 hB h4
  have hgt : 1 < CoverageSurplus (G:=G) B := by
    apply lt_of_not_ge
    intro h
    by_cases h2 : B.card = 2
    · exact coverage_two_impossible hc hS hn45 hpair hB h2 h
    · exact coverage_three_impossible hc hS hn45 hpair hB (by omega) h
  obtain ⟨n,hn⟩ := coverage_surplus_twice_integer hc hS
    (fun a ha => isolatedFiveOwners_subset (G:=G) (hB ha))
  have hq : (2:ℚ) < (n:ℚ) := by linarith
  have hz : (2:ℤ) < n := by exact_mod_cast hq
  have h3 : (3:ℤ) ≤ n := by omega
  have h3q : (3:ℚ) ≤ (n:ℚ) := by exact_mod_cast h3
  linarith

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.coverage_other_count_one
#print axioms Main7A2.Lean1R143.coverage_three_full_margin
#print axioms Main7A2.Lean1R143.coverage_three_impossible
#print axioms Main7A2.Lean1R143.coverage_surplus_ge_three_halves_of_two_isolated
