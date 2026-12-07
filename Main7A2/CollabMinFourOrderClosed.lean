import Main7A2.CollabMinFourOrder
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem min_four_equality_five_population (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v)
    (heq : ((degreeVertices G 4).card:ℤ)=2*inducedExcess G 5 univ) :
    2*(degreeClass G 5).card≤(degreeClass G 6).card := by
  let Q := degreeClass G 6
  let B := degreeClass G 5
  have hlo := sum_le_sum (s:=B) (fun v _ => min_four_full_row_two hc v)
  simp only [sum_const,nsmul_eq_mul] at hlo
  change (B.card:ℤ)*2≤edgesBetween G B Q at hlo
  have hrow (q : V) (hq : q∈Q) : neighboursIn G B q≤1 := by
    have hd := (mem_degreeClass G q 6).1 hq
    have hshare := SixDensityR5.every_full_support_is_shared_at_equality G
      (edge_minimal hc) hc.degree_le_six hmin (six_density_four_privacy hc) heq hd
    have he : SixDensityR5.neighboursOfDegree G 4 q=(degreeClass G 4).filter (G.Adj q) := by
      ext a
      simp [SixDensityR5.neighboursOfDegree,degreeClass,degreeVertices,and_comm]
    rw [he] at hshare
    have hcount : neighboursIn G (degreeClass G 4) q=2 := by
      rw [r35c_neighboursIn_card,hshare]
      norm_num
    obtain ⟨a,ha⟩ := card_pos.mp (show 0<((degreeClass G 4).filter (G.Adj q)).card by omega)
    have hf := six_full_row_of_low hc (mem_filter.mp ha).2
      (by have := (mem_degreeClass G a 4).1 (mem_filter.mp ha).1; omega)
    have ha4 := (mem_degreeClass G a 4).1 (mem_filter.mp ha).1
    have hs := min_four_row_sum_bound hc q
    change 7-(G.degree a:ℤ)≤neighboursIn G Q q at hf
    change neighboursIn G (degreeClass G 4) q+neighboursIn G B q+neighboursIn G Q q≤6 at hs
    omega
  have hhi := sum_le_sum (s:=Q) hrow
  simp only [sum_const,nsmul_eq_mul,mul_one] at hhi
  change edgesBetween G Q B≤(Q.card:ℤ) at hhi
  rw [edgesBetween_comm G Q B] at hhi
  change 2*B.card≤Q.card
  omega

/-- All minimum-degree-four failures of the six-density inequality
are even-order graphs on at most twelve vertices. -/
theorem min_four_bad_order_le_twelve (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2) :
    Even (Fintype.card V) ∧ Fintype.card V≤12 := by
  obtain ⟨hev,hex,hlo,hhi,hQ⟩ :=
    six_density_four_residue_unconditional hc hmin (by omega)
  have hbudget := min_four_clean_budget hc hmin
  have hfive := min_four_five_population hc hmin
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
  have ho := order_layers hc
  change 2≤(degreeClass G 4).card at hlo
  change (degreeClass G 4).card≤4 at hhi
  change (degreeClass G 6).card=(degreeClass G 4).card+2 at hQ
  refine ⟨hev,?_⟩
  obtain ⟨k,hk⟩ := hev
  by_cases h4 : (degreeClass G 4).card=4
  · have heq : ((degreeVertices G 4).card:ℤ)=2*inducedExcess G 5 univ := by
      rw [hex]
      change ((degreeClass G 4).card:ℤ)=2*2
      omega
    have hstrong := min_four_equality_five_population hc hmin heq
    omega
  · omega

end Main7A2.Collab
#print axioms Main7A2.Collab.min_four_equality_five_population
#print axioms Main7A2.Collab.min_four_bad_order_le_twelve
