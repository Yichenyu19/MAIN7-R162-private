import Main7A2.Lean1R143IndependentQ0PhysicalSets
import Main7A2.Lean1R143Q0FiniteBridge

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000

namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial Main7A2.AuditSpecial.MarkedBudget
open ThreeOwnerArithmetic
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Complete q=0 graph adapter: no extra numerical hypotheses are
passed by the caller. The four named objects are the actual owner,
private, mixed and marked sets. -/
theorem q0_three_independent_impossible_labelled
    (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y z : V} (hset : FiveVertices G = {x,y,z})
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hind : ∀ a ∈ FiveVertices G, ∀ b ∈ FiveVertices G, ¬ G.Adj a b)
    (hm : ∀ a ∈ FiveVertices G, (MidFiveSlots G a).card = 0) : False := by
  classical
  have hA : (FiveVertices G).card = 3 := by rw [hset]; simp [hxy,hxz,hyz]
  have hx : x ∈ FiveVertices G := by rw [hset]; simp
  have hy : y ∈ FiveVertices G := by rw [hset]; simp
  have hz : z ∈ FiveVertices G := by rw [hset]; simp
  have dx := (mem_filter.mp hx).2
  have dy := (mem_filter.mp hy).2
  have dz := (mem_filter.mp hz).2
  have iso (v : V) (hv : v ∈ FiveVertices G) (u : V) (e : G.Adj v u) :
      G.degree u ≠ 5 := fun d => hind v hv u (mem_filter.mpr ⟨mem_univ _,d⟩) e
  let A := three_owner_q0_row hc hS hA dx (iso x hx)
  let B := three_owner_q0_row hc hS hA dy (iso y hy)
  let C := three_owner_q0_row hc hS hA dz (iso z hz)
  let F := fullNeighbours G
  let S := ThreeOwnerSixRow G
  let P := ActualFiveReceivers G
  let M := MixedOwned G
  have hAs : A.six = (S x).card := rfl
  have hBs : B.six = (S y).card := rfl
  have hCs : C.six = (S z).card := rfl
  have hAp : A.priv = (F x ∩ P).card := by
    change (PNeighbours G x).card = _
    rw [three_owner_private_inter]
  have hBp : B.priv = (F y ∩ P).card := by
    change (PNeighbours G y).card = _
    rw [three_owner_private_inter]
  have hCp : C.priv = (F z ∩ P).card := by
    change (PNeighbours G z).card = _
    rw [three_owner_private_inter]
  have hAd : A.dbl = (F x).card - A.priv := rfl
  have hBd : B.dbl = (F y).card - B.priv := rfl
  have hCd : C.dbl = (F z).card - C.priv := rfl
  have hca := three_owner_q0_score_exact hc hS hA dx (iso x hx) (hm x hx)
  have hcb := three_owner_q0_score_exact hc hS hA dy (iso y hy) (hm y hy)
  have hcc := three_owner_q0_score_exact hc hS hA dz (iso z hz) (hm z hz)
  change (A.score:ℚ) = 6*clmzCharge G x at hca
  change (B.score:ℚ) = 6*clmzCharge G y at hcb
  change (C.score:ℚ) = 6*clmzCharge G z at hcc
  have hmarks := three_owner_mark_union hset
  have hJ := three_owner_six_incidence hset hxy hxz hyz
  clear_value A B C
  have hsigma : (∑ v ∈ FiveVertices G, clmzCharge G v) =
      clmzCharge G x+clmzCharge G y+clmzCharge G z := by
    rw [hset]
    simp [hxy,hxz,hyz,add_assoc]
  have he : edgesBetween G (FiveVertices G) (FiveVertices G) = 0 := by
    unfold edgesBetween
    apply sum_eq_zero
    intro v hv
    rw [r35c_neighboursIn_card]
    have hh : (FiveVertices G).filter (G.Adj v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact hind v hv u (mem_filter.mp hu).1 (mem_filter.mp hu).2
    simp [hh]
  have hE := r97_exact_ordinary_budget hc hS
  have hB := r97_exact_marked_budget hc hS
  have hBudget := r95_budget_nonneg hc
  have hL : ((Budget G).toNat:ℤ) = Budget G := Int.toNat_of_nonneg hBudget
  have hg0 : P.card = 0 → (degreeClass G 3).card = 0 := fun h =>
    r99_no_cubic_without_private_five hc hS (card_eq_zero.mp h)
  have hg1 : (PrivateQuarticSupports G).card = 0 → P.card = 1 →
      (degreeClass G 3).card = 0 := by
    intro hn hp
    have hminA := q0_score_min A
    have hminB := q0_score_min B
    have hminC := q0_score_min C
    have hqa : (3:ℚ) ≤ A.score := by exact_mod_cast hminA
    have hqb : (3:ℚ) ≤ B.score := by exact_mod_cast hminB
    have hqc : (3:ℚ) ≤ C.score := by exact_mod_cast hminC
    have hZ : (ActualClean G).card = 0 := by
      by_contra hZ
      have hZq : (1:ℚ) ≤ (ActualClean G).card := by
        exact_mod_cast (show 1 ≤ (ActualClean G).card by omega)
      rw [hsigma,hn] at hE
      norm_num at hE
      linarith
    exact r99_no_cubic_single_private_five hc hS (card_eq_zero.mp hZ)
      (card_eq_zero.mp hn) (by change P.card ≤ 1; omega)
  have hbound (u : V) (hu : u ∈ FiveVertices G)
      (hr : (S u).card = 2) : (F u ∩ M).card ≤ 1 := by
    have du := (mem_filter.mp hu).2
    have h4 : ∀ v, G.Adj u v → G.degree v ≠ 4 :=
      fun v e d => r44c_no_tight45 G hc hS d du e.symm
    have hh := r68_five_six_full_partition hc du h4 (iso u hu)
    change (fullNeighbours G u).card + (ThreeOwnerSixRow G u).card = 5 at hh
    change (ThreeOwnerSixRow G u).card = 2 at hr
    exact three_owner_mixed_row_le_one hc hS du (iso u hu) (by omega)
  have capAB := three_owner_pair_cap hc hS dx dy hxy (hind x hx y hy)
  have capAC := three_owner_pair_cap hc hS dx dz hxz (hind x hx z hz)
  have capBC := three_owner_pair_cap hc hS dy dz hyz (hind y hy z hz)
  have strAB := three_owner_pair_strong_cap hc hS dx dy hxy (hind x hx y hy)
  have strAC := three_owner_pair_strong_cap hc hS dx dz hxz (hind x hx z hz)
  have strBC := three_owner_pair_strong_cap hc hS dy dz hyz (hind y hy z hz)
  have disAB := three_owner_marks_disjoint hc dx dy hxy (hind x hx y hy)
  have disAC := three_owner_marks_disjoint hc dx dz hxz (hind x hx z hz)
  have disBC := three_owner_marks_disjoint hc dy dz hyz (hind y hy z hz)
  have hmark : 3*(MarkedSix G).card ≤
      (S x).card+(S y).card+(S z).card+2*(Budget G).toNat+M.card+
        2*(PrivateQuarticSupports G).card+(degreeClass G 3).card := by
    have hh := marked_three_general hc hS
    rw [hJ,← hL] at hh
    exact_mod_cast hh
  have hexcess : A.score+B.score+C.score+6*((ActualClean G).card:ℤ)+
      3*((PrivateQuarticSupports G).card:ℤ)=12 := by
    have hh : (A.score:ℚ)+B.score+C.score+6*((ActualClean G).card:ℚ)+
        3*((PrivateQuarticSupports G).card:ℚ)=12 := by
      rw [hsigma] at hE
      linarith
    exact_mod_cast hh
  have hslack : 3*(((Budget G).toNat:ℤ)+(M.card:ℤ))+9 =
      2*(A.score+B.score+C.score)+15*((ActualClean G).card:ℤ) := by
    rw [hL]
    have hh : 3*((Budget G:ℚ)+(M.card:ℚ))+9 =
        2*((A.score:ℚ)+B.score+C.score)+15*((ActualClean G).card:ℚ) := by
      rw [hsigma,he,hA] at hB
      change (Budget G:ℚ) = 4*(clmzCharge G x+clmzCharge G y+clmzCharge G z)+
        0+5*((ActualClean G).card:ℚ)-3-(M.card:ℚ) at hB
      linarith
    exact_mod_cast hh
  have hPar := r97_quartic_boundary_even hc hS
  exact q0_finite_bridge A B C (F x) (F y) (F z) (S x) (S y) (S z)
    P M (MarkedSix G) (Budget G).toNat (PrivateQuarticSupports G).card
    (degreeClass G 3).card (ActualClean G).card hAs hBs hCs hAp hBp hCp hAd hBd hCd
    (private_mixed_disjoint hc hS) (three_owner_single_regions hc hS hset hxy hxz hyz)
    (three_owner_no_triple hc hS hset hA (hm x hx)) (hbound x hx) (hbound y hy) (hbound z hz)
    capAB capAC capBC strAB strAC strBC disAB disAC disBC hmarks hmark hg0 hg1 hexcess hslack hPar.1 hPar.2.2

theorem q0_three_independent_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hA : (FiveVertices G).card = 3)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    (hm : ∀ y ∈ FiveVertices G, (MidFiveSlots G y).card = 0) : False := by
  classical
  obtain ⟨x,y,z,hxy,hxz,hyz,hset⟩ := card_three_labels (FiveVertices G) hA
  exact q0_three_independent_impossible_labelled hc hS hset hxy hxz hyz hind hm

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.q0_three_independent_impossible
