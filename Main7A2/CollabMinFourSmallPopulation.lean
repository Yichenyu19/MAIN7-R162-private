import Main7A2.CollabMinFourSmallCapacity
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem min_four_two_row_clean_budget (hc : SixCritical G) :
    9*(degreeClass G 4).card+
      3*((degreeClass G 4).filter (fun a => (FullRow G a).card=2)).card+
      6*(CleanSix G).card ≤ 6*(degreeClass G 6).card := by
  let Q := degreeClass G 6
  let A := Q.filter (fun q => (SixDensityR5.neighboursOfDegree G 4 q).card≠0)
  have hsub : A⊆Q\CleanSix G := by
    intro q hq
    obtain ⟨hqQ,hqa⟩ := mem_filter.mp hq
    refine mem_sdiff.mpr ⟨hqQ,?_⟩
    intro hclean
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hqa)
    obtain ⟨e,hd⟩ := (neighboursOfDegree_mem (G:=G) 4 q a).1 ha
    have h := (mem_filter.mp hclean).2 a e
    omega
  have hcsub : CleanSix G⊆Q := filter_subset _ _
  have hcard := card_le_card hsub
  rw [card_sdiff_of_subset hcsub] at hcard
  have hcc := card_le_card hcsub
  have hb := min_four_two_row_budget hc
  change 9*(degreeClass G 4).card+3*((degreeClass G 4).filter (fun a => (FullRow G a).card=2)).card≤6*A.card at hb
  change 9*(degreeClass G 4).card+3*((degreeClass G 4).filter (fun a => (FullRow G a).card=2)).card+6*(CleanSix G).card≤6*Q.card
  omega

/-- Joint resource inequality: receipt slack plus incidences. -/
theorem min_four_population_tradeoff (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v) :
    2*(degreeClass G 5).card+6*(degreeClass G 4).card+(CleanSix G).card≤
      5*(degreeClass G 6).card := by
  have hb := min_four_two_row_clean_budget hc
  have hi := min_four_quartic_incidence hc
  have hj := min_four_joint_capacity hc hmin
  have hf := min_four_incidence_two hc (degreeClass G 5)
  omega

theorem min_four_two_quartic_no_four_fives (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v)
    (h4 : (degreeClass G 4).card=2) (h6 : (degreeClass G 6).card=4)
    (h5 : (degreeClass G 5).card=4) : False := by
  let A := degreeClass G 4
  let B := degreeClass G 5
  let Q := degreeClass G 6
  let T := A.filter (fun a => (FullRow G a).card=2)
  have ht := min_four_population_tradeoff hc hmin
  have hc0 : (CleanSix G).card=0 := by omega
  have hj := min_four_joint_capacity hc hmin
  have hA := min_four_incidence_two hc A
  have hB := min_four_incidence_two hc B
  change 2*(A.card:ℤ)≤edgesBetween G A Q at hA
  change 2*(B.card:ℤ)≤edgesBetween G B Q at hB
  change edgesBetween G A Q+edgesBetween G B Q≤3*(Q.card:ℤ)+(CleanSix G).card at hj
  have hAc : A.card=2 := h4
  have hBc : B.card=4 := h5
  have hQc : Q.card=4 := h6
  have hBE : edgesBetween G B Q=8 := by omega
  have hAE : edgesBetween G A Q=4 := by omega
  have hi := min_four_quartic_incidence hc
  change 3*(A.card:ℤ)-(T.card:ℤ)≤edgesBetween G A Q at hi
  have hT : 0<T.card := by omega
  obtain ⟨a,haT⟩ := card_pos.mp hT
  obtain ⟨haA,haRow⟩ := mem_filter.mp haT
  have ha4 := (mem_degreeClass G a 4).1 haA
  have hBrow : ∀ b∈B, neighboursIn G Q b=2 := by
    have he : (∑ _b∈B,(2:ℤ))=∑ b∈B,neighboursIn G Q b := by
      change (∑ _b∈B,(2:ℤ))=edgesBetween G B Q
      simp [hBE,hBc,nsmul_eq_mul]
    intro b hb
    exact ((sum_eq_sum_iff_of_le (fun b _ => min_four_full_row_two hc b)).mp he b hb).symm
  have hsub : G.neighborFinset a⊆FullRow G a∪(A.erase a) := by
    intro v hv
    have e := (G.mem_neighborFinset a v).1 hv
    have hlo := hmin v
    have hhi := hc.degree_le_six v
    by_cases hv6 : G.degree v=6
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,hv6⟩)
    by_cases hv4 : G.degree v=4
    · exact mem_union_right _ (mem_erase.mpr ⟨e.ne.symm,(mem_degreeClass G v 4).2 hv4⟩)
    have hv5 : G.degree v=5 := by omega
    have h := hBrow v ((mem_degreeClass G v 5).2 hv5)
    have hf := six_full_row_of_low hc e.symm (by omega)
    change 7-(G.degree a:ℤ)≤neighboursIn G Q v at hf
    omega
  have hh := card_le_card hsub
  rw [G.card_neighborFinset_eq_degree,ha4] at hh
  have hle := card_union_le (FullRow G a) (A.erase a)
  rw [card_erase_of_mem haA,hAc,haRow] at hle
  omega

theorem min_four_remaining_fives_le_two (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2) :
    (degreeClass G 4).card≤3 ∧ (degreeClass G 5).card≤2 ∧ Fintype.card V≤10 := by
  obtain ⟨hev,_,hlo,hhi,hQ⟩ := six_density_four_residue_unconditional hc hmin (by omega)
  change 2≤(degreeClass G 4).card at hlo
  change (degreeClass G 4).card≤4 at hhi
  change (degreeClass G 6).card=(degreeClass G 4).card+2 at hQ
  have h4ne : (degreeClass G 4).card≠4 := fun h =>
    min_four_equality_four_impossible hc hmin hbad h
  have h2 : (degreeClass G 2).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have h := (mem_degreeClass G v 2).1 hv
    have := hmin v
    omega
  have h3 : (degreeClass G 3).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have h := (mem_degreeClass G v 3).1 hv
    have := hmin v
    omega
  have ht := min_four_population_tradeoff hc hmin
  have ho := order_layers hc
  obtain ⟨k,hk⟩ := hev
  have h5ne : (degreeClass G 5).card≠4 := by
    intro h5
    have h4 : (degreeClass G 4).card=2 := by omega
    exact min_four_two_quartic_no_four_fives hc hmin h4 (by omega) h5
  exact ⟨by omega,by omega,by omega⟩

end Main7A2.Collab
#print axioms Main7A2.Collab.min_four_population_tradeoff
#print axioms Main7A2.Collab.min_four_two_quartic_no_four_fives
#print axioms Main7A2.Collab.min_four_remaining_fives_le_two
