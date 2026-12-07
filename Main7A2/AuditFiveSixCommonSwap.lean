import Main7A2.AuditFiveSixMigrate
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A swap of two jointly present colours preserves the jointly
present palette; even a root on the component presents both. -/
theorem common_palette_swap_common {x y : V}
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (a b : Fin 7) (z : V) (ha : a ∈ commonPresent φ) (hb : b ∈ commonPresent φ) :
    commonPresent (φ.kempeSwap a b z) = commonPresent φ := by
  classical
  have hp (v : V) (hv : v = x ∨ v = y) (c : Fin 7) :
      (φ.kempeSwap a b z).Missing v c ↔ φ.Missing v c := by
    have hpa : ¬ φ.Missing v a := by
      rcases hv with rfl | rfl
      · exact (mem_filter.mp ha).2.1
      · exact (mem_filter.mp ha).2.2
    have hpb : ¬ φ.Missing v b := by
      rcases hv with rfl | rfl
      · exact (mem_filter.mp hb).2.1
      · exact (mem_filter.mp hb).2.2
    by_cases h : (φ.twoColour a b).Reachable z v
    · rw [φ.missing_kempeSwap a b c z v h]
      by_cases hca : c = a
      · subst c; rw [Equiv.swap_apply_left]; simp [hpa,hpb]
      by_cases hcb : c = b
      · subst c; rw [Equiv.swap_apply_right]; simp [hpa,hpb]
      rw [Equiv.swap_apply_of_ne_of_ne hca hcb]
    · exact φ.missing_kempeSwap_of_not_reachable a b c z v h
  ext c
  simp only [commonPresent,mem_filter,mem_univ,true_and]
  rw [hp x (.inl rfl),hp y (.inr rfl)]

/-- If the common-colour chain from the retained six leaf avoids
the five centre, it can be used to prepare the migratable table. -/
theorem five_six_common_swap_payment (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hs : φ.colour R.stemS ∉ commonPresent φ)
    (ht : φ.colour R.stemT ∈ commonPresent φ)
    (a : Fin 7) (ha : φ.Missing s a)
    (hsep : ¬ (φ.twoColour a (φ.colour R.stemT)).Reachable s y) :
    (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ) ≤
      clmzCharge G y := by
  classical
  let b := φ.colour R.stemT
  have haR := five_six_retained_six_missing hc R.edge R.dx R.dy R.ds R.sx φ R.stemS hs ha
  let ψ := φ.kempeSwap a b s
  have hR : commonPresent ψ = commonPresent φ := common_palette_swap_common φ a b s haR ht
  have hS := φ.kempeSwap_colour_of_not_reachable a b R.stemS hsep
  have hT := φ.kempeSwap_colour_of_not_reachable a b R.stemT hsep
  have hs' : ψ.colour R.stemS ∉ commonPresent ψ := by rw [hR,hS]; exact hs
  have hm : ψ.Missing s (ψ.colour R.stemT) := by
    rw [hT]
    exact (φ.missing_kempeSwap a b b s s SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact ha)
  exact five_six_migrate_payment hc R ψ hs' hm

/-- A hypothetical unpaid vertex in the one-retained-six branch
forces the remaining common six stem to lie on a complete physical
chain from the retained six leaf. -/
theorem five_six_unpaid_common_chain (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hs : φ.colour R.stemS ∉ commonPresent φ)
    (hunpaid : clmzCharge G y <
      (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ)) :
    ∃ a : Fin 7, φ.Missing s a ∧ a ∈ commonPresent φ ∧
      φ.colour R.stemT ∈ commonPresent φ ∧ a ≠ φ.colour R.stemT ∧
      (φ.twoColour a (φ.colour R.stemT)).Reachable s y := by
  classical
  have ht : φ.colour R.stemT ∈ commonPresent φ := by
    by_contra hn
    exact (not_lt_of_ge (TwoSixTable.five_payment (R := R) ⟨φ,hs,hn⟩ hc)) hunpaid
  obtain ⟨a,h⟩ := six_missing_singleton R.edge R.ds R.sx R.stemS.ne.symm φ
  have ha : φ.Missing s a := by
    have hm : a ∈ φ.retainedMissing univ s := by rw [h]; simp
    exact (mem_filter.mp hm).2
  have haR := five_six_retained_six_missing hc R.edge R.dx R.dy R.ds R.sx φ R.stemS hs ha
  have hne : a ≠ φ.colour R.stemT := by
    intro he
    exact (not_lt_of_ge (five_six_migrate_payment hc R φ hs (he ▸ ha))) hunpaid
  refine ⟨a,ha,haR,ht,hne,?_⟩
  by_contra hn
  exact (not_lt_of_ge (five_six_common_swap_payment hc R φ hs ht a ha hn)) hunpaid

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.common_palette_swap_common
#print axioms Main7A2.AuditSpecial.five_six_common_swap_payment
#print axioms Main7A2.AuditSpecial.five_six_unpaid_common_chain
