import Main7A2.R65CAllLongResidue
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The remaining long-owner configuration cannot have four sixes.
Each five owner meets at most one six. -/
theorem r65c_five_owner_six_le_three (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hgood : NearGoodFiveFive G)
    (ha : (degreeClass G 5).card=5) (hd : (PairedFive G).card=2)
    (hw : (degreeClass G 6).card ≤ 4) (hz : (ActualClean G).card=0)
    {x y : V} (e : G.Adj x y) (hx : G.degree x=5) (hy : G.degree y=5) :
    (degreeClass G 6).card ≤ 3 := by
  classical
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  let D := PairedFive G
  have hlong := r65c_five_owner_all_long hc hS hmin hgood ha hd hw e hx hy
  obtain ⟨_,_,_,_,hT,_,_⟩ := r65c_five_owner_support_pool hc hS hmin hgood ha hd e hx hy
  have hpoint (v : V) (hv : v ∈ A) : neighboursIn G W v ≤ 1 := by
    by_cases hvD : v ∈ D
    · have h := r64c_five_six_point_bound hc hS hmin hgood hv
      simpa [D,hvD] using h
    · have hvO : v ∈ degreeClass G 5 \ PairedFive G := mem_sdiff.mpr ⟨hv,hvD⟩
      have hF := congrArg Finset.card (hlong v hvO)
      rw [hT] at hF
      have hQ : neighboursIn G Q v = 4 := by
        rw [r35c_neighboursIn_card,← r60c_fullNeighbours_eq_filter]
        exact_mod_cast hF
      have hA : 0 ≤ neighboursIn G A v := by
        rw [r35c_neighboursIn_card]
        positivity
      have hp := r57c_min_five_partition hc hmin v
      rw [(mem_degreeClass G v 5).1 hv] at hp
      change neighboursIn G A v+neighboursIn G W v+neighboursIn G Q v=5 at hp
      omega
  have hJ := sum_le_sum (s := A) hpoint
  simp only [sum_const,nsmul_eq_mul,mul_one] at hJ
  change edgesBetween G A W ≤ (A.card:ℤ) at hJ
  have hAA := (r64c_paired_five_incidence hc hS hmin hgood).1
  change edgesBetween G A A = ((PairedFive G).card:ℤ) at hAA
  have hi := (r63c_min_five_joint_load hc hS hmin hgood).2
  change 4*(W.card:ℤ) ≤ edgesBetween G A W+16-2*(A.card:ℤ)+
    2*((ActualClean G).card:ℤ)+2*edgesBetween G A A at hi
  change A.card=5 at ha
  change W.card ≤ 3
  omega

/-- The adjacent branch has only one possible order above fourteen. -/
theorem r65c_adjacent_order_le_fifteen (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hgood : NearGoodFiveFive G) {x y : V}
    (e : G.Adj x y) (hx : G.degree x=5) (hy : G.degree y=5) :
    Fintype.card V ≤ 14 ∨
      (Fintype.card V=15 ∧ (degreeClass G 5).card=5 ∧
        (PairedFive G).card=2 ∧ (degreeClass G 6).card=3 ∧
        (ActualClean G).card=0) := by
  rcases r64c_adjacent_residue_five hc hS hmin hgood e hx hy with h | ⟨ha,hd,hwlo,hwhi,hz⟩
  · exact .inl h
  · have hw := r65c_five_owner_six_le_three hc hS hmin hgood ha hd hwhi hz e hx hy
    have hn := r57c_min_five_order hc hS hmin
    exact .inr ⟨by omega,ha,hd,by omega,hz⟩

/-- All even-order minimum-five cases are now covered, conditional
only on the explicit five-five instance of CLMZ 2.11. -/
theorem r65c_min_five_even_matching (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hgood : NearGoodFiveFive G) (heven : Even (Fintype.card V)) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  by_cases hind : ∀ x y, G.degree x=5 → G.degree y=5 → ¬ G.Adj x y
  · exact r60c_independent_even_perfect_matching hc hS hmin hind heven
  push_neg at hind
  obtain ⟨x,y,hx,hy,e⟩ := hind
  rcases r65c_adjacent_order_le_fifteen hc hS hmin hgood e hx hy with h | ⟨hn,_,_,_,_⟩
  · exact r53c_small_even_perfect_matching hc hmin h heven
  · rw [hn] at heven
    exact False.elim ((by decide : ¬ Even (15:ℕ)) heven)

end Main7A2
#print axioms Main7A2.r65c_five_owner_six_le_three
#print axioms Main7A2.r65c_adjacent_order_le_fifteen
#print axioms Main7A2.r65c_min_five_even_matching
