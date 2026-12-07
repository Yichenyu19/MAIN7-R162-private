import Main7A2.AuditR90MarkedCredit
import Main7A2.AuditR95TripleClosed

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000

namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Number of members of B adjacent to a full support q. -/
def CoverageCount (B : Finset V) (q : V) : ℕ :=
  (B.filter (fun y => G.Adj y q)).card

/-- Vertices isolated in the induced subgraph on five-vertices. -/
def IsolatedFiveOwners : Finset V :=
  (FiveVertices G).filter (fun y => ∀ z, G.Adj y z → G.degree z ≠ 5)

theorem isolatedFiveOwners_subset :
    IsolatedFiveOwners (G:=G) ⊆ FiveVertices G :=
  filter_subset _ _

/-- The physical full supports meeting B. This is not a ClosedFiveBlock. -/
def CoverageSupport (B : Finset V) : Finset V :=
  (degreeClass G 7).filter (fun q => 0 < CoverageCount (G:=G) B q)

/-- Redistribute each support's FiveCredit equally among the members
of B that it actually meets, then subtract the owner's unit cost. -/
def CoverageShare (B : Finset V) (y : V) : ℚ :=
  (∑ q ∈ CoverageSupport (G:=G) B,
    if G.Adj y q then
      FiveCredit G q / (CoverageCount (G:=G) B q : ℚ)
    else 0) - 1

/-- The R92 physical coverage surplus, expressed by FiveCredit. -/
def CoverageSurplus (B : Finset V) : ℚ :=
  (∑ q ∈ CoverageSupport (G:=G) B, FiveCredit G q) - (B.card:ℚ)

/-- Exact conservation of the physical-support redistribution. -/
theorem coverage_total_identity (B : Finset V) :
    (∑ y ∈ B, CoverageShare (G:=G) B y) =
      CoverageSurplus (G:=G) B := by
  classical
  unfold CoverageShare CoverageSurplus
  rw [sum_sub_distrib]
  rw [sum_comm]
  have hinner (q : V) (hq : q ∈ CoverageSupport (G:=G) B) :
      (∑ y ∈ B, if G.Adj y q then
        FiveCredit G q / (CoverageCount (G:=G) B q : ℚ) else 0) =
        FiveCredit G q := by
    have hpos : 0 < CoverageCount (G:=G) B q :=
      (mem_filter.mp hq).2
    have hposQ : (0:ℚ) < (CoverageCount (G:=G) B q : ℚ) := by
      exact_mod_cast hpos
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul]
    have hcard : (B.filter (fun y => G.Adj y q)).card =
        CoverageCount (G:=G) B q := rfl
    rw [hcard]
    field_simp
  rw [sum_congr rfl hinner]
  simp only [sum_const, nsmul_eq_mul]
  ring

/-- For each owner, redistribution does not reduce its original
ordinary five-charge. This is an incidence-count inequality:
|B ∩ N(q)| ≤ |V5 ∩ N(q)|. -/
theorem coverage_share_ge_charge
    (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hn45 : ∀ x y, G.degree x = 5 → G.degree y = 4 → ¬ G.Adj x y)
    {B : Finset V} (hB : B ⊆ FiveVertices G)
    {y : V} (hy : y ∈ B) :
    clmzCharge G y ≤ CoverageShare (G:=G) B y := by
  classical
  have hy5 : G.degree y = 5 := (mem_filter.mp (hB hy)).2
  have hpoint : clmzCharge G y =
      -1 + ∑ q ∈ degreeClass G 7,
        if G.Adj y q then (1:ℚ) / ((lowHits G q).card:ℚ) else 0 := by
    rw [clmzCharge_eq_net,hy5]
    norm_num
    simp_rw [full_five_credit hc hS hn45 hy5]
    have hh :
        (∑ q : V, if q ∈ degreeClass G 7 ∧ G.Adj y q then
          (1:ℚ) / ((lowHits G q).card:ℚ) else 0) =
        ∑ q ∈ degreeClass G 7,
          if G.Adj y q then (1:ℚ) / ((lowHits G q).card:ℚ) else 0 := by
      rw [← sum_subset (subset_univ (degreeClass G 7))
        (f := fun q => if q ∈ degreeClass G 7 ∧ G.Adj y q then
          (1:ℚ) / ((lowHits G q).card:ℚ) else 0)]
      · exact sum_congr rfl (fun q hq => by simp [hq])
      · intro q _ hq
        simp [hq]
    rw [hh]
    simp only [one_div]
  have hfilter :
      (CoverageSupport (G:=G) B).filter (fun q => G.Adj y q) =
        (degreeClass G 7).filter (fun q => G.Adj y q) := by
    ext q
    constructor
    · intro hq
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩
    · intro hq
      obtain ⟨hq7,hqy⟩ := mem_filter.mp hq
      have hpos : 0 < CoverageCount (G:=G) B q :=
        card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hqy⟩⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hq7,hpos⟩,hqy⟩
  have hsum :
      (∑ q ∈ CoverageSupport (G:=G) B,
        if G.Adj y q then
          FiveCredit G q / (CoverageCount (G:=G) B q:ℚ) else 0) ≥
      ∑ q ∈ degreeClass G 7,
        if G.Adj y q then (1:ℚ) / ((lowHits G q).card:ℚ) else 0 := by
    rw [← sum_filter,← sum_filter,hfilter]
    apply sum_le_sum
    intro q hq
    have hq7 := (mem_filter.mp hq).1
    have hqy := (mem_filter.mp hq).2
    have hcountpos : 0 < CoverageCount (G:=G) B q :=
      card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hqy⟩⟩
    have hcountle :
        (CoverageCount (G:=G) B q:ℤ) ≤
          neighboursIn G (FiveVertices G) q := by
      have hsub :
          B.filter (fun z => G.Adj z q) ⊆
            (FiveVertices G).filter (fun z => G.Adj q z) := by
        intro z hz
        obtain ⟨hzB,hzq⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hB hzB,hzq.symm⟩
      have hcard := card_le_card hsub
      rw [r35c_neighboursIn_card]
      exact_mod_cast hcard
    have hlowmem : y ∈ lowHits G q :=
      (mem_lowHits G q y).2 ⟨hqy.symm,by rw [hy5]⟩
    have hlowpos : 0 < (lowHits G q).card :=
      card_pos.mpr ⟨y,hlowmem⟩
    have hcountposQ : (0:ℚ) < (CoverageCount (G:=G) B q:ℚ) := by
      exact_mod_cast hcountpos
    have hlowposQ : (0:ℚ) < ((lowHits G q).card:ℚ) := by
      exact_mod_cast hlowpos
    have hcountleQ :
        (CoverageCount (G:=G) B q:ℚ) ≤
          (neighboursIn G (FiveVertices G) q:ℚ) := by
      exact_mod_cast hcountle
    have hterm :
        (1:ℚ) / ((lowHits G q).card:ℚ) ≤
          FiveCredit G q / (CoverageCount (G:=G) B q:ℚ) := by
      apply (le_div_iff₀ hcountposQ).2
      unfold FiveCredit
      field_simp
      exact hcountleQ
    simpa using hterm
  unfold CoverageShare
  rw [hpoint]
  linarith

/-- Basic lower bound for every physical subset of five-vertices.
The R92 application below restricts to isolated owners explicitly. -/
theorem coverage_surplus_ge_quarter_card
    (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hn45 : ∀ x y, G.degree x = 5 → G.degree y = 4 → ¬ G.Adj x y)
    {B : Finset V} (hB : B ⊆ FiveVertices G) :
    (B.card:ℚ)/4 ≤ CoverageSurplus (G:=G) B := by
  rw [← coverage_total_identity]
  have hshare := sum_le_sum (s := B)
    (fun y hy => coverage_share_ge_charge hc hS hn45 hB hy)
  have hcharge := sum_le_sum (s := B)
    (fun y hy => r94_five_quarter hc hS (mem_filter.mp (hB hy)).2)
  simp only [sum_const, nsmul_eq_mul] at hcharge
  linarith

/-- Every physical support meeting B has credit 1 (pure) or 1/2
(mixed four-five). This does not assert that B is closed. -/
theorem coverage_support_credit
    (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : B ⊆ FiveVertices G)
    {q : V} (hq : q ∈ CoverageSupport (G:=G) B) :
    FiveCredit G q = 1 ∨ FiveCredit G q = 1/2 := by
  classical
  have hq7 : G.degree q = 7 := (mem_degreeClass G q 7).1
    ((mem_filter.mp hq).1)
  have hpos : 0 < CoverageCount (G:=G) B q := (mem_filter.mp hq).2
  obtain ⟨y,hyq⟩ := card_pos.mp hpos
  have hyB : y ∈ B := (mem_filter.mp hyq).1
  have hyAdj : G.Adj y q := (mem_filter.mp hyq).2
  have hy5 : G.degree y = 5 := (mem_filter.mp (hB hyB)).2
  have hyLow : y ∈ lowHits G q :=
    (mem_lowHits G q y).2 ⟨hyAdj.symm,by rw [hy5]⟩
  by_cases hzero : neighboursIn G (Low G) q = 0
  · have hsplit := lowHits_split (G:=G) q
    have hcard : ((lowHits G q).card:ℤ) =
        neighboursIn G (FiveVertices G) q := by omega
    have hcardQ : ((lowHits G q).card:ℚ) = (neighboursIn G (FiveVertices G) q:ℚ) := by exact_mod_cast hcard
    unfold FiveCredit
    rw [hcardQ]
    have hfivepos : 0 < neighboursIn G (FiveVertices G) q := by
      have hpos' : 0 < ((FiveVertices G).filter (fun z => G.Adj q z)).card :=
        card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hy5⟩,hyAdj.symm⟩⟩
      rw [r35c_neighboursIn_card]
      exact_mod_cast hpos'
    left
    exact div_self (by exact_mod_cast (ne_of_gt hfivepos))
  · have hlowpos : 0 < neighboursIn G (Low G) q := by
      have hn : 0 ≤ neighboursIn G (Low G) q := by rw [r35c_neighboursIn_card]; positivity
      omega
    have hlowcard : 0 < ((Low G).filter (G.Adj q)).card := by
      rw [r35c_neighboursIn_card] at hlowpos
      exact_mod_cast hlowpos
    obtain ⟨z,hz⟩ := card_pos.mp hlowcard
    have hzLow : z ∈ Low G := (mem_filter.mp hz).1
    have hzq : G.Adj z q := (mem_filter.mp hz).2.symm
    have hzdeg : G.degree z = 4 := by
      have hmin := r68_ordinary_min_degree hc hS z
      have hle := (mem_filter.mp hzLow).2
      by_cases h3 : G.degree z = 3
      · have hsingle := r68_cubic_neighbour_private hc hS h3 hzq
        have hne : y ≠ z := by
          intro he
          rw [← he,hy5] at hle
          omega
        have hmem : y ∈ lowHits G q := hyLow
        rw [hsingle] at hmem
        simp at hmem
        exact False.elim (hne hmem)
      · omega
    have hqfull : q ∈ fullNeighbours G z :=
      (mem_fullNeighbours G z q).2 ⟨hzq,hq7⟩
    have hcap := r95_quartic_Q3_closed hc hS hzdeg hqfull
    have hsplit := lowHits_split (G:=G) q
    have hfivepos : 0 < neighboursIn G (FiveVertices G) q := by
      have hpos' : 0 < ((FiveVertices G).filter (fun v => G.Adj q v)).card :=
        card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hy5⟩,hyAdj.symm⟩⟩
      rw [r35c_neighboursIn_card]
      exact_mod_cast hpos'
    have hlowpos' : 0 < neighboursIn G (Low G) q := hlowpos
    have hcounts :
        neighboursIn G (FiveVertices G) q = 1 ∧
        neighboursIn G (Low G) q = 1 := by
      omega
    rcases hcounts with ⟨hf,hl⟩
    have hcard : (lowHits G q).card = 2 := by
      omega
    unfold FiveCredit
    rw [hf,hcard]
    norm_num

/-- The support credit is half-integral, so F(B) is half-integral. -/
theorem coverage_surplus_twice_integer
    (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : B ⊆ FiveVertices G) :
    ∃ n : ℤ, 2 * CoverageSurplus (G:=G) B = (n:ℚ) := by
  classical
  let P := (CoverageSupport (G:=G) B).filter
    (fun q => FiveCredit G q = 1)
  let M := (CoverageSupport (G:=G) B).filter
    (fun q => FiveCredit G q = 1/2)
  have hP : P ⊆ CoverageSupport (G:=G) B := filter_subset _ _
  have hM : M ⊆ CoverageSupport (G:=G) B := filter_subset _ _
  have hdis : Disjoint P M := by
    apply disjoint_left.mpr
    intro q hp hm
    have h1 := (mem_filter.mp hp).2
    have h2 := (mem_filter.mp hm).2
    linarith
  have hcover : P ∪ M = CoverageSupport (G:=G) B := by
    ext q
    constructor
    · intro hq
      rcases mem_union.mp hq with hq | hq
      · exact hP hq
      · exact hM hq
    · intro hq
      rcases coverage_support_credit hc hS hB hq with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hq,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hq,h⟩)
  have hsumP : (∑ q ∈ P, FiveCredit G q) = (P.card:ℚ) := by
    calc
      _ = ∑ q ∈ P, (1:ℚ) := sum_congr rfl (fun q hq => (mem_filter.mp hq).2)
      _ = _ := by simp
  have hsumM : (∑ q ∈ M, FiveCredit G q) = (M.card:ℚ)/2 := by
    calc
      _ = ∑ q ∈ M, (1/2:ℚ) := sum_congr rfl (fun q hq => (mem_filter.mp hq).2)
      _ = _ := by simp; ring
  have hsum :
      (∑ q ∈ CoverageSupport (G:=G) B, FiveCredit G q) =
        (P.card:ℚ) + (M.card:ℚ)/2 := by
    rw [← hcover,sum_union hdis,hsumP,hsumM]
  refine ⟨(2*(P.card:ℤ) + (M.card:ℤ) - 2*(B.card:ℤ)),?_⟩
  unfold CoverageSurplus
  rw [hsum]
  push_cast
  ring

/-- The large-set part of R92 coverage surplus: for isolated-owner
subsets with at least five members, F(B) ≥ 3/2. The small cases
remain separate and are not inferred from ClosedFiveBlock results. -/
theorem coverage_surplus_ge_three_halves_of_five_isolated
    (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hn45 : ∀ x y, G.degree x = 5 → G.degree y = 4 → ¬ G.Adj x y)
    {B : Finset V} (hB : B ⊆ IsolatedFiveOwners (G:=G))
    (hcard : 5 ≤ B.card) :
    (3/2:ℚ) ≤ CoverageSurplus (G:=G) B := by
  have hB5 : B ⊆ FiveVertices G := fun y hy =>
    isolatedFiveOwners_subset (G:=G) (hB hy)
  obtain ⟨n,hn⟩ := coverage_surplus_twice_integer hc hS hB5
  have hquarter := coverage_surplus_ge_quarter_card hc hS hn45 hB5
  have hcardQ : (5:ℚ) ≤ (B.card:ℚ) := by exact_mod_cast hcard
  have hlo : (5:ℚ)/2 ≤ (n:ℚ) := by
    rw [← hn]
    nlinarith
  have hmulQ : (5:ℚ) ≤ 2 * (n:ℚ) := by linarith
  have hmulZ : (5:ℤ) ≤ 2*n := by exact_mod_cast hmulQ
  have hn3 : (3:ℤ) ≤ n := by omega
  have hn3Q : (3:ℚ) ≤ (n:ℚ) := by exact_mod_cast hn3
  linarith [hn,hn3Q]

end Main7A2.Lean1R143

#print axioms Main7A2.Lean1R143.coverage_total_identity
#print axioms Main7A2.Lean1R143.coverage_share_ge_charge
#print axioms Main7A2.Lean1R143.coverage_surplus_ge_quarter_card
#print axioms Main7A2.Lean1R143.coverage_support_credit
#print axioms Main7A2.Lean1R143.coverage_surplus_twice_integer
#print axioms Main7A2.Lean1R143.coverage_surplus_ge_three_halves_of_five_isolated
