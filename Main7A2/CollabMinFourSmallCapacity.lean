import Main7A2.CollabMinFourEqualityClosed
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem min_four_active_full_three (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v) {q : V}
    (hq : q∈degreeClass G 6) (hn : q∉CleanSix G) :
    3≤neighboursIn G (degreeClass G 6) q := by
  have hx : ¬ ∀ a, G.Adj q a → 5≤G.degree a := fun h => hn (mem_filter.mpr ⟨hq,h⟩)
  push Not at hx
  obtain ⟨a,e,ha⟩ := hx
  have hd : G.degree a=4 := by have := hmin a; omega
  have hf := six_full_row_of_low hc e (by omega)
  change 7-(G.degree a:ℤ)≤neighboursIn G (degreeClass G 6) q at hf
  omega

theorem min_four_joint_capacity (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v) :
    edgesBetween G (degreeClass G 4) (degreeClass G 6) +
      edgesBetween G (degreeClass G 5) (degreeClass G 6) ≤
        3*((degreeClass G 6).card:ℤ)+(CleanSix G).card := by
  let Q := degreeClass G 6
  let A := degreeClass G 4
  let B := degreeClass G 5
  have hrow (q : V) (hq : q∈Q) :
      neighboursIn G A q+neighboursIn G B q≤3+(if q∈CleanSix G then (1:ℤ) else 0) := by
    have hsum := min_four_row_sum_bound hc q
    change neighboursIn G A q+neighboursIn G B q+neighboursIn G Q q≤6 at hsum
    by_cases h : q∈CleanSix G
    · have htwo := min_four_full_row_two hc q
      change 2≤neighboursIn G Q q at htwo
      simp only [h,if_true]
      omega
    · have hthree := min_four_active_full_three hc hmin hq h
      change 3≤neighboursIn G Q q at hthree
      simp only [h,if_false,add_zero]
      omega
  have h := sum_le_sum (s:=Q) hrow
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have hs : (∑ q∈Q, if q∈CleanSix G then (1:ℤ) else 0)=(CleanSix G).card := by
    rw [← sum_filter]
    have he : Q.filter (fun q => q∈CleanSix G)=CleanSix G := by
      ext q
      simp only [mem_filter]
      exact ⟨fun hh => hh.2,fun hh => ⟨(mem_filter.mp hh).1,hh⟩⟩
    rw [he]
    simp
  rw [hs] at h
  change edgesBetween G Q A+edgesBetween G Q B≤(Q.card:ℤ)*3+(CleanSix G).card at h
  rw [edgesBetween_comm G Q A,edgesBetween_comm G Q B] at h
  change edgesBetween G A Q+edgesBetween G B Q≤3*(Q.card:ℤ)+(CleanSix G).card
  omega

theorem min_four_incidence_two (hc : SixCritical G) (A : Finset V) :
    2*(A.card:ℤ)≤edgesBetween G A (degreeClass G 6) := by
  have h := sum_le_sum (s:=A) (fun v _ => min_four_full_row_two hc v)
  simpa [edgesBetween,nsmul_eq_mul,mul_comm] using h

theorem min_four_receipt_of_two (hc : SixCritical G)
    {a : V} (ha : G.degree a=4) (hrow : (FullRow G a).card=2) :
    SixDensityR5.receipt G a=12 := by
  rw [fullRow_eq_neighboursOfDegree6] at hrow
  unfold SixDensityR5.receipt
  calc
    _ = ∑ q∈SixDensityR5.neighboursOfDegree G 6 a, (6:ℕ) := by
      apply sum_congr rfl
      intro q hq
      rw [six_density_two_private hc ha hrow hq]
    _ = 12 := by simp [hrow]

theorem min_four_two_row_budget (hc : SixCritical G) :
    9*(degreeClass G 4).card+
      3*((degreeClass G 4).filter (fun a => (FullRow G a).card=2)).card ≤
        6*((degreeClass G 6).filter (fun q => (SixDensityR5.neighboursOfDegree G 4 q).card≠0)).card := by
  let A := degreeClass G 4
  let T := A.filter (fun a => (FullRow G a).card=2)
  have hl (a : V) (ha : a∈A) :
      9+(if (FullRow G a).card=2 then 3 else 0) ≤ SixDensityR5.receipt G a := by
    have hd := (mem_degreeClass G a 4).1 ha
    by_cases h : (FullRow G a).card=2
    · rw [if_pos h,min_four_receipt_of_two hc hd h]
    · rw [if_neg h,Nat.add_zero]
      exact (MinFourBudget.receipt_local G (edge_minimal hc) hc.degree_le_six (six_density_four_privacy hc) hd).1
  have h := sum_le_sum (s:=A) hl
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have ht : (∑ a∈A, if (FullRow G a).card=2 then (3:ℕ) else 0)=T.card*3 := by
    rw [← sum_filter]
    simp [T]
  rw [ht] at h
  change A.card*9+T.card*3≤(∑ a∈A, SixDensityR5.receipt G a) at h
  have hh := MinFourBudget.total_receipt_le_active G
  change (∑ a∈A, SixDensityR5.receipt G a)≤((degreeClass G 6).filter (fun q => (SixDensityR5.neighboursOfDegree G 4 q).card≠0)).card*6 at hh
  change 9*A.card+3*T.card≤6*((degreeClass G 6).filter (fun q => (SixDensityR5.neighboursOfDegree G 4 q).card≠0)).card
  omega

theorem min_four_quartic_incidence (hc : SixCritical G) :
    3*((degreeClass G 4).card:ℤ) -
      ((degreeClass G 4).filter (fun a => (FullRow G a).card=2)).card ≤
        edgesBetween G (degreeClass G 4) (degreeClass G 6) := by
  let A := degreeClass G 4
  let Q := degreeClass G 6
  let T := A.filter (fun a => (FullRow G a).card=2)
  have hl (a : V) (_ : a∈A) :
      (if (FullRow G a).card=2 then (2:ℤ) else 3)≤neighboursIn G Q a := by
    have htwo := min_four_full_row_two hc a
    change 2≤neighboursIn G Q a at htwo
    have he : FullRow G a=Q.filter (G.Adj a) := by
      ext v
      simp [FullRow,Q,degreeClass,degreeVertices,and_comm]
    have heq : neighboursIn G Q a=((FullRow G a).card:ℤ) := by
      rw [r35c_neighboursIn_card,he]
    split_ifs <;> omega
  have h := sum_le_sum (s:=A) hl
  have he : (∑ a∈A, if (FullRow G a).card=2 then (2:ℤ) else 3)=3*(A.card:ℤ)-(T.card:ℤ) := by
    calc
      _ = ∑ a∈A, ((3:ℤ) - if (FullRow G a).card=2 then 1 else 0) := by
        apply sum_congr rfl
        intro a _
        split_ifs <;> norm_num
      _ = _ := by
        rw [sum_sub_distrib,← sum_filter]
        simp [T,nsmul_eq_mul,mul_comm]
  rw [he] at h
  exact h

end Main7A2.Collab
#print axioms Main7A2.Collab.min_four_joint_capacity
#print axioms Main7A2.Collab.min_four_two_row_budget
#print axioms Main7A2.Collab.min_four_quartic_incidence
