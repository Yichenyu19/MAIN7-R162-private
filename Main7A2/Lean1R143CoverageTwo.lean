import Main7A2.Lean1R143CoverageSingleton
import Main7A2.AuditR110ThreeHigh

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000

namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The only external local contract used in the two- and three-owner cases. -/
def CoverageDoubleSixBound (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x y : V, G.degree x = 5 → G.degree y = 5 →
    x ≠ y → ¬ G.Adj x y →
    2 ≤ ((G.neighborFinset x).filter (fun a => G.degree a = 6)).card →
    ((fullNeighbours G x).filter (G.Adj y)).card ≤ 1

def CoveragePay (B : Finset V) (q : V) : ℚ :=
  FiveCredit G q / (CoverageCount (G:=G) B q:ℚ)

theorem coverage_count_pos_le (B : Finset V) {y q : V}
    (hy : y ∈ B) (hq : q ∈ fullNeighbours G y) :
    0 < CoverageCount (G:=G) B q ∧ CoverageCount (G:=G) B q ≤ B.card := by
  exact ⟨card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,((mem_fullNeighbours G y q).1 hq).1⟩⟩,
    card_le_card (filter_subset _ _)⟩

theorem coverage_row_credit_cases (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : B ⊆ FiveVertices G)
    {y q : V} (hy : y ∈ B) (hq : q ∈ fullNeighbours G y) :
    FiveCredit G q = 1 ∨ (FiveCredit G q = 1/2 ∧ CoverageCount (G:=G) B q = 1) := by
  classical
  have dy := (mem_filter.mp (hB hy)).2
  obtain ⟨ey,dq⟩ := (mem_fullNeighbours G y q).1 hq
  have hp := coverage_count_pos_le (G:=G) B hy hq
  have hqS : q ∈ CoverageSupport (G:=G) B :=
    mem_filter.mpr ⟨(mem_degreeClass G q 7).2 dq,hp.1⟩
  rcases coverage_support_credit hc hS hB hqS with h|h
  · exact .inl h
  · right
    refine ⟨h,?_⟩
    obtain ⟨z,hzy,ez,dz⟩ := half_credit_quartic_arm hc hS dy hq h
    have hzL := (mem_lowHits G q z).2 ⟨ez,by omega⟩
    have hcap := r95_quartic_Q3_closed hc hS dz
      ((mem_fullNeighbours G z q).2 ⟨ez.symm,dq⟩)
    have hsub : B.filter (fun a => G.Adj a q) ⊆ (lowHits G q).erase z := by
      intro a ha
      have da := (mem_filter.mp (hB (mem_filter.mp ha).1)).2
      have haz : a ≠ z := by intro h'; rw [h',dz] at da; omega
      exact mem_erase.mpr ⟨haz,(mem_lowHits G q a).2 ⟨(mem_filter.mp ha).2.symm,by omega⟩⟩
    have hcard := card_le_card hsub
    rw [card_erase_of_mem hzL] at hcard
    change CoverageCount (G:=G) B q ≤ (lowHits G q).card - 1 at hcard
    omega

theorem coverage_pay_ge_inv (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : B ⊆ FiveVertices G) {y q : V} (hy : y ∈ B)
    (hq : q ∈ fullNeighbours G y) (m : ℕ) (hm : 2 ≤ m)
    (hcap : CoverageCount (G:=G) B q ≤ m) :
    (1:ℚ)/(m:ℚ) ≤ CoveragePay (G:=G) B q := by
  have hpos := (coverage_count_pos_le (G:=G) B hy hq).1
  have hp : (0:ℚ) < (CoverageCount (G:=G) B q:ℚ) := by exact_mod_cast hpos
  have hmQ : (2:ℚ) ≤ (m:ℚ) := by exact_mod_cast hm
  have hmP : (0:ℚ) < (m:ℚ) := by linarith
  unfold CoveragePay
  rcases coverage_row_credit_cases hc hS hB hy hq with h|⟨h,hc1⟩
  · rw [h]
    apply (div_le_div_iff₀ hmP hp).2
    have hcQ : (CoverageCount (G:=G) B q:ℚ) ≤ (m:ℚ) := by exact_mod_cast hcap
    simpa using hcQ
  · rw [h,hc1]
    norm_num
    rw [← one_div]
    apply (div_le_iff₀ hmP).2
    linarith

theorem coverage_share_ge_row (B : Finset V) {y : V} (hy : y ∈ B)
    (a : ℚ) (h : ∀ q ∈ fullNeighbours G y, a ≤ CoveragePay (G:=G) B q) :
    (fullNeighbours G y).card * a - 1 ≤ CoverageShare (G:=G) B y := by
  have hs := sum_le_sum (s := fullNeighbours G y) h
  simp only [sum_const,nsmul_eq_mul] at hs
  rw [coverage_share_full_row (G:=G) B hy]
  unfold CoveragePay at hs
  linarith

theorem coverage_row_eq_of_share (B : Finset V) {y q : V} (hy : y ∈ B)
    (hq : q ∈ fullNeighbours G y) (a : ℚ)
    (h : ∀ t ∈ fullNeighbours G y, a ≤ CoveragePay (G:=G) B t)
    (he : CoverageShare (G:=G) B y = (fullNeighbours G y).card * a - 1) :
    CoveragePay (G:=G) B q = a := by
  classical
  let F := fullNeighbours G y
  have hsum := sum_erase_add F (CoveragePay (G:=G) B) hq
  have hrow := coverage_share_full_row (G:=G) B hy
  change CoverageShare (G:=G) B y = (∑ t ∈ F, CoveragePay (G:=G) B t) - 1 at hrow
  have hr := sum_le_sum (s := F.erase q) (fun t ht => h t (mem_erase.mp ht).2)
  simp only [sum_const,nsmul_eq_mul] at hr
  have hcard : (F.erase q).card + 1 = F.card := card_erase_add_one hq
  have hcQ : ((F.erase q).card:ℚ)+1 = (F.card:ℚ) := by exact_mod_cast hcard
  change CoverageShare (G:=G) B y = (F.card:ℚ)*a-1 at he
  have hcprod := congrArg (fun x : ℚ => x*a) hcQ
  ring_nf at hcprod
  linarith [h q hq]

theorem coverage_isolated_two_full_ge_one (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hn45 : ∀ x y, G.degree x = 5 → G.degree y = 4 → ¬ G.Adj x y)
    {B : Finset V} (hB : B ⊆ IsolatedFiveOwners (G:=G)) {y : V} (hy : y ∈ B)
    (hf : (fullNeighbours G y).card = 2) : 1 ≤ CoverageShare (G:=G) B y := by
  have hB5 : B ⊆ FiveVertices G := fun a ha => isolatedFiveOwners_subset (G:=G) (hB ha)
  have dy := (mem_filter.mp (hB5 hy)).2
  have hiso := (mem_filter.mp (hB hy)).2
  have hn4 : ∀ a, G.Adj y a → G.degree a ≠ 4 := fun a e h => hn45 y a dy h e
  have hl := r68_independent_five_charge_levels hc (r67_C_empty_low_excess hc hS) dy hn4 hiso
  dsimp only at hl
  have h1 : 1 ≤ clmzCharge G y := by
    rcases hl with h|h|h
    · omega
    · omega
    · exact h.2
  exact h1.trans (coverage_share_ge_charge hc hS hn45 hB5 hy)

theorem coverage_three_full_mixed_le_one (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y : V} (dy : G.degree y = 5) (hiso : ∀ a, G.Adj y a → G.degree a ≠ 5)
    (hf : (fullNeighbours G y).card = 3) :
    ((fullNeighbours G y).filter (fun q => FiveCredit G q = 1/2)).card ≤ 1 := by
  classical
  let D := (fullNeighbours G y).filter (fun q => FiveCredit G q = 1/2)
  by_contra hh
  change ¬ D.card ≤ 1 at hh
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨v,hv,hvn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({w}:Finset V).card < D.card by simp; omega)
  obtain ⟨hwF,hwH⟩ := mem_filter.mp hw
  obtain ⟨hvF,hvH⟩ := mem_filter.mp hv
  obtain ⟨z,hzy,ez,dz⟩ := half_credit_quartic_arm hc hS dy hwF hwH
  obtain ⟨u,huy,eu,du⟩ := half_credit_quartic_arm hc hS dy hvF hvH
  exact r106_double_strong_exclusion hc hS dy hiso hf hwF hvF
    (fun h => hvn (by simp [h])) ez eu hzy huy (by omega) (by omega)

theorem coverage_count_eq_card_all (B : Finset V) {q : V}
    (h : CoverageCount (G:=G) B q = B.card) :
    ∀ y ∈ B, G.Adj y q := by
  classical
  have he : B.filter (fun z => G.Adj z q) = B :=
    eq_of_subset_of_card_le (filter_subset _ _) (by
      change B.card ≤ CoverageCount (G:=G) B q
      rw [h])
  intro y hy
  have hy' : y ∈ B.filter (fun z => G.Adj z q) := he.symm ▸ hy
  exact (mem_filter.mp hy').2

theorem coverage_two_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hn45 : ∀ x y, G.degree x = 5 → G.degree y = 4 → ¬ G.Adj x y)
    (hpair : CoverageDoubleSixBound G)
    {B : Finset V} (hB : B ⊆ IsolatedFiveOwners (G:=G)) (h2 : B.card = 2)
    (hbad : CoverageSurplus (G:=G) B ≤ 1) : False := by
  classical
  have hB5 : B ⊆ FiveVertices G := fun y hy => isolatedFiveOwners_subset (G:=G) (hB hy)
  have hterm (y : V) (hy : y ∈ B) (q : V) (hq : q ∈ fullNeighbours G y) :
      (1/2:ℚ) ≤ CoveragePay (G:=G) B q := by
    have hcap := (coverage_count_pos_le (G:=G) B hy hq).2
    rw [h2] at hcap
    simpa using coverage_pay_ge_inv hc hS hB5 hy hq 2 (by decide) hcap
  have hbase (y : V) (hy : y ∈ B) : (1/2:ℚ) ≤ CoverageShare (G:=G) B y := by
    have hf := five_full_count_ge_two_R41 hc (mem_filter.mp (hB5 hy)).2
    by_cases he : (fullNeighbours G y).card = 2
    · linarith [coverage_isolated_two_full_ge_one hc hS hn45 hB hy he]
    · have hq : (3:ℚ) ≤ ((fullNeighbours G y).card:ℚ) := by exact_mod_cast (show 3 ≤ (fullNeighbours G y).card by omega)
      linarith [coverage_share_ge_row B hy (1/2) (hterm y hy)]
  have hsum := coverage_total_identity (G:=G) B
  have heq (y : V) (hy : y ∈ B) : CoverageShare (G:=G) B y = 1/2 := by
    have hr := sum_le_sum (s := B.erase y) (fun a ha => hbase a (mem_erase.mp ha).2)
    simp only [sum_const,nsmul_eq_mul] at hr
    rw [card_erase_of_mem hy,h2] at hr
    norm_num at hr
    have hh := sum_erase_add B (CoverageShare (G:=G) B) hy
    linarith [hbase y hy]
  obtain ⟨y,z,hyz,hB2⟩ := card_eq_two.mp h2
  have hy : y ∈ B := by rw [hB2]; simp
  have hz : z ∈ B := by rw [hB2]; simp
  have dy := (mem_filter.mp (hB5 hy)).2
  have dz := (mem_filter.mp (hB5 hz)).2
  have hiso := (mem_filter.mp (hB hy)).2
  have hn4 : ∀ a, G.Adj y a → G.degree a ≠ 4 := fun a e h => hn45 y a dy h e
  have hflo := five_full_count_ge_two_R41 hc dy
  have hfhi : (fullNeighbours G y).card ≤ 3 := by
    have hh := coverage_share_ge_row B hy (1/2) (hterm y hy)
    rw [heq y hy] at hh
    have hq : ((fullNeighbours G y).card:ℚ) ≤ 3 := by linarith
    exact_mod_cast hq
  have hf : (fullNeighbours G y).card = 3 := by
    by_contra hh
    have h := coverage_isolated_two_full_ge_one hc hS hn45 hB hy (by omega)
    linarith [heq y hy]
  have hm := coverage_three_full_mixed_le_one hc hS dy hiso hf
  let F := fullNeighbours G y
  let D := F.filter (fun q => FiveCredit G q = 1/2)
  have hcard : 2 ≤ (F \ D).card := by
    rw [card_sdiff_of_subset (filter_subset _ _)]
    change 2 ≤ F.card - D.card
    change D.card ≤ 1 at hm
    change F.card = 3 at hf
    omega
  have hsub : F \ D ⊆ F.filter (G.Adj z) := by
    intro q hq
    obtain ⟨hqF,hqD⟩ := mem_sdiff.mp hq
    have hcredit : FiveCredit G q = 1 := by
      rcases coverage_row_credit_cases hc hS hB5 hy hqF with h|h
      · exact h
      · exact False.elim (hqD (mem_filter.mpr ⟨hqF,h.1⟩))
    have hpay := coverage_row_eq_of_share B hy hqF (1/2) (hterm y hy) (by
      rw [hf,heq y hy]; norm_num)
    unfold CoveragePay at hpay
    rw [hcredit] at hpay
    have hp : (0:ℚ) < (CoverageCount (G:=G) B q:ℚ) := by
      exact_mod_cast (coverage_count_pos_le (G:=G) B hy hqF).1
    have hh := (div_eq_iff (ne_of_gt hp)).1 hpay
    have hn : (CoverageCount (G:=G) B q:ℚ) = 2 := by linarith
    have hn' : CoverageCount (G:=G) B q = B.card := by rw [h2]; exact_mod_cast hn
    exact mem_filter.mpr ⟨hqF,coverage_count_eq_card_all B hn' z hz⟩
  have hcommon := card_le_card hsub
  have hpart := r68_five_six_full_partition hc dy hn4 hiso
  have hn : ¬ G.Adj y z := fun e => hiso z e dz
  have hlim := hpair y z dy dz hyz hn (by omega)
  change (F.filter (G.Adj z)).card ≤ 1 at hlim
  omega

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.coverage_row_credit_cases
#print axioms Main7A2.Lean1R143.coverage_pay_ge_inv
#print axioms Main7A2.Lean1R143.coverage_share_ge_row
#print axioms Main7A2.Lean1R143.coverage_row_eq_of_share
#print axioms Main7A2.Lean1R143.coverage_two_impossible
