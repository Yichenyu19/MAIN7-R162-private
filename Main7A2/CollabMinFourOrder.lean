import Main7A2.CollabMinFourReceipt
import Main7A2.CollabSixMixedCapacity
import Main7A2.R80CSixTightPrivacy
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem min_four_clean_budget (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v) :
    3*(degreeClass G 4).card+2*(CleanSix G).card≤2*(degreeClass G 6).card := by
  let Q := degreeVertices G 6
  let A := Q.filter (fun q => (SixDensityR5.neighboursOfDegree G 4 q).card≠0)
  have hlow : (degreeVertices G 4).card*9≤
      ∑ a∈degreeVertices G 4, SixDensityR5.receipt G a := calc
    _ = ∑ _a∈degreeVertices G 4,(9:ℕ) := by simp
    _ ≤ _ := sum_le_sum fun a ha =>
      (MinFourBudget.receipt_local G (edge_minimal hc) hc.degree_le_six
        (six_density_four_privacy hc) (mem_filter.mp ha).2).1
  have hhigh := MinFourBudget.total_receipt_le_active G
  change (∑ a∈degreeVertices G 4, SixDensityR5.receipt G a)≤A.card*6 at hhigh
  have hsub : A⊆Q\CleanSix G := by
    intro q hq
    obtain ⟨hqQ,hqa⟩ := mem_filter.mp hq
    refine mem_sdiff.mpr ⟨hqQ,?_⟩
    intro hclean
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hqa)
    obtain ⟨e,hd⟩ := (neighboursOfDegree_mem (G:=G) 4 q a).1 ha
    have h := (mem_filter.mp hclean).2 a e
    omega
  have hcard := card_le_card hsub
  have hcsub : CleanSix G⊆Q := filter_subset _ _
  rw [card_sdiff_of_subset hcsub] at hcard
  have hcc := card_le_card hcsub
  change 3*(degreeVertices G 4).card+2*(CleanSix G).card≤2*Q.card
  omega

theorem min_four_row_sum_bound (hc : SixCritical G) (v : V) :
    neighboursIn G (degreeClass G 4) v+neighboursIn G (degreeClass G 5) v+
      neighboursIn G (degreeClass G 6) v≤6 := by
  let A := degreeClass G 4
  let B := degreeClass G 5
  let Q := degreeClass G 6
  have hab : Disjoint A B := by
    apply disjoint_left.mpr
    intro x ha hb
    have h4 := (mem_degreeClass G x 4).1 ha
    have h5 := (mem_degreeClass G x 5).1 hb
    omega
  have hq : Disjoint (A∪B) Q := by
    apply disjoint_left.mpr
    intro x hx hq
    have h6 := (mem_degreeClass G x 6).1 hq
    rcases mem_union.mp hx with h|h
    · have h4 := (mem_degreeClass G x 4).1 h
      omega
    · have h5 := (mem_degreeClass G x 5).1 h
      omega
  have hsum := neighboursIn_sdiff_add G (subset_univ ((A∪B)∪Q)) v
  rw [neighboursIn_univ,neighboursIn_disjoint_union G hq,neighboursIn_disjoint_union G hab] at hsum
  have hn : 0≤neighboursIn G (univ\((A∪B)∪Q)) v := by rw [r35c_neighboursIn_card]; positivity
  have hcap := hc.degree_le_six v
  change neighboursIn G A v+neighboursIn G B v+neighboursIn G Q v≤6
  omega

theorem min_four_full_row_two (hc : SixCritical G) (v : V) :
    2≤neighboursIn G (degreeClass G 6) v := by
  have h := full_neighbours_two hc v
  have he : (G.neighborFinset v).filter (fun x => G.degree x=6) =
      (degreeClass G 6).filter (G.Adj v) := by
    ext x
    simp [degreeClass,degreeVertices,and_comm]
  rw [he] at h
  rw [r35c_neighboursIn_card]
  exact_mod_cast h

theorem min_four_five_row (hc : SixCritical G) (hmin : ∀ v, 4≤G.degree v)
    {q : V} (hq : q∈degreeClass G 6) :
    neighboursIn G (degreeClass G 5) q ≤ 2 + if q∈CleanSix G then 2 else 0 := by
  have hsum := min_four_row_sum_bound hc q
  have htwo := min_four_full_row_two hc q
  have hn : 0≤neighboursIn G (degreeClass G 4) q := by rw [r35c_neighboursIn_card]; positivity
  by_cases hclean : q∈CleanSix G
  · simp only [hclean,if_true]
    omega
  · simp only [hclean,if_false,add_zero]
    have hx : ¬ ∀ a, G.Adj q a → 5≤G.degree a := fun h => hclean (mem_filter.mpr ⟨hq,h⟩)
    push Not at hx
    obtain ⟨a,e,ha⟩ := hx
    have hd : G.degree a=4 := by have := hmin a; omega
    have hf := six_full_row_of_low hc e (by omega)
    have hm : a∈(degreeClass G 4).filter (G.Adj q) := mem_filter.mpr ⟨(mem_degreeClass G a 4).2 hd,e⟩
    have hp := card_pos.mpr (show ((degreeClass G 4).filter (G.Adj q)).Nonempty from ⟨a,hm⟩)
    rw [r35c_neighboursIn_card] at hn
    have hpos : 1≤neighboursIn G (degreeClass G 4) q := by rw [r35c_neighboursIn_card]; omega
    change 7-(G.degree a:ℤ)≤neighboursIn G (degreeClass G 6) q at hf
    omega

theorem min_four_five_population (hc : SixCritical G) (hmin : ∀ v, 4≤G.degree v) :
    (degreeClass G 5).card≤(degreeClass G 6).card+(CleanSix G).card := by
  let Q := degreeClass G 6
  let B := degreeClass G 5
  have hlo := sum_le_sum (s:=B) (fun v _ => min_four_full_row_two hc v)
  simp only [sum_const,nsmul_eq_mul] at hlo
  change (B.card:ℤ)*2≤edgesBetween G B Q at hlo
  have hhi := sum_le_sum (s:=Q) (fun q hq => min_four_five_row hc hmin hq)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at hhi
  have hs : (∑ q∈Q, if q∈CleanSix G then (2:ℤ) else 0)=(CleanSix G).card*2 := by
    rw [← sum_filter]
    have he : Q.filter (fun q => q∈CleanSix G)=CleanSix G := by
      ext q
      simp only [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
    rw [he]
    simp [nsmul_eq_mul]
  rw [hs] at hhi
  change edgesBetween G Q B≤(Q.card:ℤ)*2+(CleanSix G).card*2 at hhi
  rw [edgesBetween_comm G Q B] at hhi
  change B.card≤Q.card+(CleanSix G).card
  omega

end Main7A2.Collab
#print axioms Main7A2.Collab.min_four_clean_budget
#print axioms Main7A2.Collab.min_four_five_population
