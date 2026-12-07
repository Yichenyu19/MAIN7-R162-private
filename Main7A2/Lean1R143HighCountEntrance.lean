import Main7A2.Lean1R143IndependentQ0PhysicalSets
import Main7A2.Lean1R143FourOwnerZeroSlackShort
import Main7A2.Lean2R158AdjacentBudget

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem independent_all_isolated
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y) :
    FiveVertices G ⊆ IsolatedFiveOwners (G:=G) := by
  intro x hx
  exact mem_filter.mpr ⟨hx,fun y e dy => hind x hx y (mem_filter.mpr ⟨mem_univ _,dy⟩) e⟩

theorem full_coverage_eq_sigma (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    CoverageSurplus (G:=G) (FiveVertices G) =
      ∑ v ∈ FiveVertices G, clmzCharge G v := by
  classical
  have hi := five_credit_identity hc hS
    (fun _ _ dx dy e => r44c_no_tight45 G hc hS dy dx e.symm)
  have hzero (q : V) (hq : q ∈ degreeClass G 7)
      (hn : q ∉ CoverageSupport (G:=G) (FiveVertices G)) : FiveCredit G q = 0 := by
    have h0 : (FiveVertices G).filter (G.Adj q) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hn (mem_filter.mpr ⟨hq,card_pos.mpr ⟨y,mem_filter.mpr
        ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.symm⟩⟩⟩)
    simp [FiveCredit,r35c_neighboursIn_card,h0]
  rw [← sum_subset (filter_subset _ _) hzero] at hi
  change (∑ q ∈ CoverageSupport (G:=G) (FiveVertices G), FiveCredit G q) -
    ((FiveVertices G).card:ℚ) = _
  change (∑ v ∈ FiveVertices G, clmzCharge G v) + ((FiveVertices G).card:ℚ) =
    ∑ q ∈ CoverageSupport (G:=G) (FiveVertices G), FiveCredit G q at hi
  linarith

theorem independent_sigma_ge_three_halves (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    (hA : 2 ≤ (FiveVertices G).card) :
    (3/2:ℚ) ≤ ∑ v ∈ FiveVertices G, clmzCharge G v := by
  rw [← full_coverage_eq_sigma hc hS]
  exact coverage_surplus_ge_three_halves hc hS (independent_all_isolated hind) hA

/-- Private supports of the removed owner are completely disjoint
from the remaining physical coverage. Thus two private supports at
one owner would force a surplus at least 5/2. -/
theorem high_count_private_row_le_one (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    (hA : 3 ≤ (FiveVertices G).card) {y : V} (hy : y ∈ FiveVertices G) :
    (PNeighbours G y).card ≤ 1 := by
  classical
  let B := (FiveVertices G).erase y
  let D := PNeighbours G y
  let C := CoverageSupport (G:=G) B
  have dy := (mem_filter.mp hy).2
  have hB : B ⊆ FiveVertices G := erase_subset _ _
  have hcard : B.card+1 = (FiveVertices G).card := by
    dsimp [B]
    rw [card_erase_of_mem hy]
    omega
  have hB2 : 2 ≤ B.card := by omega
  have hs := coverage_surplus_ge_three_halves hc hS
    (hB.trans (independent_all_isolated hind)) hB2
  have hD7 : D ⊆ degreeClass G 7 := by
    intro q hq
    exact (mem_degreeClass G q 7).2 (mem_filter.mp (mem_filter.mp hq).1).2.1
  have hcredit (q : V) (hq : q ∈ D) : FiveCredit G q = 1 := by
    have hp := (mem_filter.mp hq).1
    obtain ⟨_,_,v,dv,he⟩ := mem_filter.mp hp
    have hcnt := private_five_unique_owner hp
    unfold FiveCredit
    rw [r35c_neighboursIn_card,hcnt,he,card_singleton]
    norm_num
  have hd : Disjoint D C := by
    apply disjoint_left.mpr
    intro q hq hC
    have hF := r106_private_subset (G:=G) y hq
    have hlow := (r106_private_slot_iff dy hF).1 hq
    obtain ⟨v,hv⟩ := card_pos.mp (mem_filter.mp hC).2
    obtain ⟨hvB,ev⟩ := mem_filter.mp hv
    have dv := (mem_filter.mp (hB hvB)).2
    have hm := (mem_lowHits G q v).2 ⟨ev.symm,by omega⟩
    rw [hlow,mem_singleton] at hm
    exact (mem_erase.mp hvB).1 hm
  have hC7 : C ⊆ degreeClass G 7 := filter_subset _ _
  have hh := sum_le_sum_of_subset_of_nonneg (f := FiveCredit G)
    (union_subset hD7 hC7) (fun q _ _ => Main7A2.Lean2R158.credit_nonnegative q)
  rw [sum_union hd,sum_congr rfl hcredit,sum_const,nsmul_eq_mul,mul_one] at hh
  have hi := five_credit_identity hc hS
    (fun _ _ dx dq e => r44c_no_tight45 G hc hS dq dx e.symm)
  have hb := r97_exact_ordinary_budget hc hS
  have hZ : (0:ℚ) ≤ (ActualClean G).card := by positivity
  have hN : (0:ℚ) ≤ (PrivateQuarticSupports G).card := by positivity
  have hcardQ : (B.card:ℚ)+1 = (FiveVertices G).card := by exact_mod_cast hcard
  change (3/2:ℚ) ≤ (∑ q ∈ C, FiveCredit G q)-(B.card:ℚ) at hs
  have hP : (D.card:ℚ) ≤ 3/2 := by linarith
  change D.card ≤ 1
  by_contra hn
  have hP2 : (2:ℚ) ≤ D.card := by exact_mod_cast (show 2 ≤ D.card by omega)
  linarith

theorem high_count_quartic_profile (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    (ha : 4 ≤ (FiveVertices G).card) (hk : (degreeClass G 4).Nonempty) :
    (FiveVertices G).card = 4 ∧ (∑ v ∈ FiveVertices G, clmzCharge G v) = 2 ∧
      Budget G = 0 ∧ ActualClean G = ∅ ∧ PrivateQuarticSupports G = ∅ ∧
      (MixedOwned G).card = 4 := by
  classical
  have hσ := independent_sigma_ge_three_halves hc hS hind (by omega)
  have he : edgesBetween G (FiveVertices G) (FiveVertices G) = 0 := by
    unfold edgesBetween
    apply sum_eq_zero
    intro v hv
    rw [r35c_neighboursIn_card]
    have hh : (FiveVertices G).filter (G.Adj v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hind v hv w (mem_filter.mp hw).1 (mem_filter.mp hw).2
    simp [hh]
  let a := (FiveVertices G).card
  let b := (MixedOwned G).card
  let n := (PrivateQuarticSupports G).card
  let z := (ActualClean G).card
  let σ := ∑ v ∈ FiveVertices G, clmzCharge G v
  let l := Budget G
  have hb := r97_exact_ordinary_budget hc hS
  change σ+(z:ℚ)+(n:ℚ)/2=2 at hb
  have hL := r97_exact_marked_budget hc hS
  rw [he] at hL
  change (l:ℚ)=4*σ+0+5*(z:ℚ)-(a:ℚ)-(b:ℚ) at hL
  have hl : (0:ℚ) ≤ (l:ℚ) := by exact_mod_cast r95_budget_nonneg hc
  have hn : (0:ℚ) ≤ (n:ℚ) := by positivity
  have hz : (0:ℚ) ≤ (z:ℚ) := by positivity
  have hza : z=0 := by
    by_contra h
    have hh : (1:ℚ) ≤ (z:ℚ) := by exact_mod_cast (show 1 ≤ z by omega)
    change (3/2:ℚ) ≤ σ at hσ
    linarith
  have hpar := r97_quartic_boundary_even hc hS
  change Even (n+b) ∧ 2*(degreeClass G 4).card≤n+b ∧ n+b≠2 at hpar
  have hkpos := card_pos.mpr hk
  obtain ⟨hEven,hkbound,hnot⟩ := hpar
  obtain ⟨t,ht⟩ := hEven
  have hnb : 4 ≤ n+b := by omega
  have hbound : a+b+2*n ≤ 8 := by
    rw [hza] at hb hL
    norm_num at hb hL
    have hh : (a:ℚ)+(b:ℚ)+2*(n:ℚ) ≤ 8 := by linarith
    exact_mod_cast hh
  change 4 ≤ a at ha
  have hn0 : n=0 := by omega
  have ha4 : a=4 := by omega
  have hb4 : b=4 := by omega
  have hs2 : σ=2 := by rw [hza,hn0] at hb; norm_num at hb; linarith
  have hl0 : l=0 := by
    rw [hza,ha4,hb4,hs2] at hL
    norm_num at hL
    exact_mod_cast hL
  exact ⟨ha4,hs2,hl0,card_eq_zero.mp hza,card_eq_zero.mp hn0,hb4⟩

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.high_count_private_row_le_one
#print axioms Main7A2.Lean1R143.high_count_quartic_profile
