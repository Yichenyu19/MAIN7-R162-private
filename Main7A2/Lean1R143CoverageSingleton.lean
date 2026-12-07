import Main7A2.Lean1R143CoverageFour

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000

namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem half_credit_quartic_arm (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y q : V} (dy : G.degree y = 5) (hq : q ∈ fullNeighbours G y)
    (hhalf : FiveCredit G q = 1/2) :
    ∃ z, z ≠ y ∧ G.Adj q z ∧ G.degree z = 4 := by
  classical
  obtain ⟨ey,dq⟩ := (mem_fullNeighbours G y q).1 hq
  have hyL := (mem_lowHits G q y).2 ⟨ey.symm,by omega⟩
  have hp : 0 < (lowHits G q).card := card_pos.mpr ⟨y,hyL⟩
  have hlow : 0 < neighboursIn G (Low G) q := by
    have hn : 0 ≤ neighboursIn G (Low G) q := by rw [r35c_neighboursIn_card]; positivity
    by_contra h
    have he : neighboursIn G (Low G) q = 0 := by omega
    have hh := lowHits_split (G:=G) q
    have heq : ((lowHits G q).card:ℚ) = (neighboursIn G (FiveVertices G) q:ℚ) := by
      exact_mod_cast (show ((lowHits G q).card:ℤ) = neighboursIn G (FiveVertices G) q by omega)
    have hpQ : (0:ℚ) < ((lowHits G q).card:ℚ) := by exact_mod_cast hp
    unfold FiveCredit at hhalf
    rw [← heq,div_self (ne_of_gt hpQ)] at hhalf
    norm_num at hhalf
  rw [r35c_neighboursIn_card] at hlow
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((Low G).filter (G.Adj q)).card by omega)
  have dzle := (mem_filter.mp (mem_filter.mp hz).1).2
  have ez := (mem_filter.mp hz).2
  have dzmin := r68_ordinary_min_degree hc hS z
  have hzy : z ≠ y := by intro h; rw [h,dy] at dzle; omega
  have dz4 : G.degree z = 4 := by
    by_cases dz3 : G.degree z = 3
    · have he := r68_cubic_neighbour_private hc hS dz3 ez.symm
      rw [he,mem_singleton] at hyL
      exact False.elim (hzy hyL.symm)
    · omega
  exact ⟨z,hzy,ez,dz4⟩

theorem singleton_credit_formula (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y : V} (dy : G.degree y = 5) :
    CoverageSurplus (G:=G) {y} =
      ((fullNeighbours G y).card:ℚ) -
      (((fullNeighbours G y).filter (fun q => FiveCredit G q = 1/2)).card:ℚ)/2 - 1 := by
  classical
  let F := fullNeighbours G y
  let D := F.filter (fun q => FiveCredit G q = 1/2)
  have hy : y ∈ ({y}:Finset V) := by simp
  have hB : ({y}:Finset V) ⊆ FiveVertices G := by
    intro z hz
    rw [mem_singleton] at hz
    subst z
    exact mem_filter.mpr ⟨mem_univ _,dy⟩
  have hcount (q : V) (hq : q ∈ F) : CoverageCount (G:=G) {y} q = 1 := by
    have e := ((mem_fullNeighbours G y q).1 hq).1
    unfold CoverageCount
    have he : ({y}:Finset V).filter (fun z => G.Adj z q) = {y} := by
      ext z
      simp only [mem_filter,mem_singleton]
      exact ⟨fun h => h.1,fun h => ⟨h,h.symm ▸ e⟩⟩
    rw [he,card_singleton]
  have hcredit (q : V) (hq : q ∈ F) : FiveCredit G q = 1 ∨ FiveCredit G q = 1/2 := by
    obtain ⟨e,d⟩ := (mem_fullNeighbours G y q).1 hq
    apply coverage_support_credit hc hS hB
    exact mem_filter.mpr ⟨(mem_degreeClass G q 7).2 d,by rw [hcount q hq]; decide⟩
  have hsum := coverage_total_identity (G:=G) ({y}:Finset V)
  rw [sum_singleton,coverage_share_full_row (G:=G) {y} hy] at hsum
  have hs : (∑ q ∈ F, FiveCredit G q / (CoverageCount (G:=G) {y} q:ℚ)) =
      ∑ q ∈ F, FiveCredit G q := by
    apply sum_congr rfl
    intro q hq
    simp [hcount q hq]
  have hc' : (∑ q ∈ F, FiveCredit G q) = (F.card:ℚ) - (D.card:ℚ)/2 := by
    have he : ∀ q ∈ F, FiveCredit G q = 1 - (if FiveCredit G q = 1/2 then (1/2:ℚ) else 0) := by
      intro q hq
      rcases hcredit q hq with h|h <;> norm_num [h]
    rw [sum_congr rfl he,sum_sub_distrib,← sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    change (F.card:ℚ)*1 - (D.card:ℚ)*(1/2) = _
    ring
  change (∑ q ∈ F, FiveCredit G q / (CoverageCount (G:=G) {y} q:ℚ)) - 1 = _ at hsum
  rw [hs,hc'] at hsum
  exact hsum.symm

theorem singleton_coverage_margin_rigidity (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y : V} (dy : G.degree y = 5)
    (hiso : ∀ a, G.Adj y a → G.degree a ≠ 5) :
    1 ≤ CoverageSurplus (G:=G) {y} ∧
    (CoverageSurplus (G:=G) {y} = 1 →
      ((G.neighborFinset y).filter (fun a => G.degree a = 6)).card = 3 ∧
      (fullNeighbours G y).card = 2 ∧ (PNeighbours G y).card = 2) := by
  classical
  let F := fullNeighbours G y
  let D := F.filter (fun q => FiveCredit G q = 1/2)
  let S := (G.neighborFinset y).filter (fun a => G.degree a = 6)
  have hn4 : ∀ a, G.Adj y a → G.degree a ≠ 4 :=
    fun a e h => r44c_no_tight45 G hc hS h dy e.symm
  have hpart := r68_five_six_full_partition hc dy hn4 hiso
  change F.card + S.card = 5 at hpart
  have hF := five_full_count_ge_two_R41 hc dy
  change 2 ≤ F.card at hF
  have hD : D.card ≤ F.card := card_le_card (filter_subset _ _)
  have he := singleton_credit_formula hc hS dy
  change CoverageSurplus (G:=G) {y} = (F.card:ℚ) - (D.card:ℚ)/2 - 1 at he
  have h3 : F.card = 3 → D.card ≤ 1 := by
    intro hF3
    by_contra hh
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < D.card by omega)
    obtain ⟨v,hv,hvn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({w}:Finset V).card < D.card by simp; omega)
    obtain ⟨hwF,hwH⟩ := mem_filter.mp hw
    obtain ⟨hvF,hvH⟩ := mem_filter.mp hv
    obtain ⟨z,hzy,ez,dz⟩ := half_credit_quartic_arm hc hS dy hwF hwH
    obtain ⟨u,huy,eu,du⟩ := half_credit_quartic_arm hc hS dy hvF hvH
    exact r106_double_strong_exclusion hc hS dy hiso hF3 hwF hvF
      (fun h => hvn (by simp [h])) ez eu hzy huy (by omega) (by omega)
  have h4 : F.card = 4 → D.card ≤ 3 := by
    intro hF4
    by_contra hh
    have hDF : D = F := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    obtain ⟨x,hxS⟩ := card_eq_one.mp (show S.card = 1 by omega)
    have hx : x ∈ S := by rw [hxS]; simp
    obtain ⟨ex,dx⟩ := mem_filter.mp hx
    have exy := (G.mem_neighborFinset y x).1 ex
    let R : FourStrongRoot G x y :=
      { edge := exy.symm
        dx := dx
        dy := dy
        arms := fun w ew hwx => by
          have hwF : w ∈ F := by
            rcases r106_isolated_full_or_six hc hS dy hiso ew with hd | hw
            · have h : w ∈ S := mem_filter.mpr ⟨(G.mem_neighborFinset y w).2 ew,hd⟩
              rw [hxS,mem_singleton] at h
              exact False.elim (hwx h)
            · exact hw
          have hwD : w ∈ D := hDF.symm ▸ hwF
          obtain ⟨z,hzy,ez,dz⟩ := half_credit_quartic_arm hc hS dy hwF (mem_filter.mp hwD).2
          have hzx : z ≠ x := by intro h; rw [h,dx] at dz; omega
          exact ⟨((mem_fullNeighbours G y w).1 hwF).2,z,hzx,hzy,ez,by omega⟩ }
    exact r100_ordinary_four_strong_impossible hc hS R
  have h2 : F.card = 2 → D.card = 0 := by
    intro hF2
    by_contra hn
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < D.card by omega)
    obtain ⟨hwF,hwH⟩ := mem_filter.mp hw
    obtain ⟨z,hzy,ez,dz⟩ := half_credit_quartic_arm hc hS dy hwF hwH
    have hL := five_two_full_all_private hc dy hF2 hn4 w hwF
    have hzL := (mem_lowHits G w z).2 ⟨ez,by omega⟩
    rw [hL,mem_singleton] at hzL
    exact hzy hzL
  have hstrict : F.card ≠ 2 → 1 < CoverageSurplus (G:=G) {y} := by
    intro hn
    have hc' : F.card = 3 ∨ F.card = 4 ∨ F.card = 5 := by omega
    rcases hc' with h|h|h
    · have hd : (D.card:ℚ) ≤ 1 := by exact_mod_cast h3 h
      rw [h] at he
      norm_num at he
      linarith
    · have hd : (D.card:ℚ) ≤ 3 := by exact_mod_cast h4 h
      rw [h] at he
      norm_num at he
      linarith
    · have hd : (D.card:ℚ) ≤ 5 := by exact_mod_cast (show D.card ≤ 5 by omega)
      rw [h] at he
      norm_num at he
      linarith
  by_cases hf2 : F.card = 2
  · have hd := h2 hf2
    rw [hf2,hd] at he
    norm_num at he
    have hp := five_two_full_two_receivers hc dy hf2 hn4
    have hple := card_le_card (r106_private_subset (G:=G) y)
    change (PNeighbours G y).card ≤ F.card at hple
    have hS3 : S.card = 3 := by omega
    exact ⟨by linarith,fun _ => ⟨hS3,hf2,by omega⟩⟩
  · have h := hstrict hf2
    exact ⟨by linarith,fun heq => False.elim (by linarith)⟩

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.half_credit_quartic_arm
#print axioms Main7A2.Lean1R143.singleton_credit_formula
#print axioms Main7A2.Lean1R143.singleton_coverage_margin_rigidity
