import Main7A2.R64CPairedIncidence
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An isolated five with three six neighbours uses a unit of charge.
It cannot coexist with a paired five-edge and at least four owners. -/
theorem r64c_isolated_six_bound (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (hgood : NearGoodFiveFive G)
    (ha : 4 ≤ (degreeClass G 5).card) (hd : 2 ≤ (PairedFive G).card)
    {v : V} (hv : v ∈ degreeClass G 5 \ PairedFive G) :
    neighboursIn G (degreeClass G 6) v ≤ 2 := by
  classical
  let A := degreeClass G 5
  let D := PairedFive G
  let O := A \ D
  change v ∈ O at hv
  have hDA : D ⊆ A := filter_subset _ _
  have hcard := card_sdiff_add_card_eq_card hDA
  change O.card+D.card=A.card at hcard
  have hvA := (mem_sdiff.mp hv).1
  have hv5 := (mem_degreeClass G v 5).1 hvA
  have hn5 (w : V) (e : G.Adj v w) : G.degree w ≠ 5 :=
    fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvA,w,e,h⟩)
  have hn4 (w : V) (_ : G.Adj v w) : G.degree w ≠ 4 := by
    have := hmin w
    omega
  have hf := r68_five_six_full_partition hc hv5 hn4 hn5
  have hW : (degreeClass G 6).filter (G.Adj v) =
      (G.neighborFinset v).filter (fun w => G.degree w = 6) := by
    ext w
    simp only [mem_filter,mem_degreeClass,SimpleGraph.mem_neighborFinset]
    tauto
  by_contra hn
  rw [r35c_neighboursIn_card,hW] at hn
  have hlevels := r68_independent_five_charge_levels hc (r67_C_empty_low_excess hc hS) hv5 hn4 hn5
  dsimp only at hlevels
  have hvcharge : 1 ≤ clmzCharge G v := by
    rcases hlevels with h | h | h
    · omega
    · omega
    · exact h.2
  have hD (u : V) (hu : u ∈ D) : (1/2:ℚ) ≤ clmzCharge G u := by
    obtain ⟨huA,w,e,hw⟩ := mem_filter.mp hu
    exact r63c_adjacent_five_half hc hS hmin hgood e.symm hw ((mem_degreeClass G u 5).1 huA)
  have hO (u : V) (hu : u ∈ O) : (1/4:ℚ) ≤ clmzCharge G u := by
    obtain ⟨huA,huD⟩ := mem_sdiff.mp hu
    exact r43c_ordinary_five_quarter hc hS ((mem_degreeClass G u 5).1 huA)
      (fun w e h => huD (mem_filter.mpr ⟨huA,w,e,h⟩))
  have hsD := sum_le_sum (s := D) hD
  have hsO := sum_le_sum (s := O.erase v) (fun u hu => hO u (mem_erase.mp hu).2)
  simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hv] at hsD hsO
  have hp := card_pos.mpr (show O.Nonempty from ⟨v,hv⟩)
  rw [Nat.cast_sub (by omega : 1 ≤ O.card)] at hsO
  norm_num at hsO
  have hsplit := sum_sdiff (f := clmzCharge G) hDA
  change (∑ u ∈ O, clmzCharge G u) + (∑ u ∈ D, clmzCharge G u) =
    ∑ u ∈ A, clmzCharge G u at hsplit
  have hsplit' := sum_erase_add (f := clmzCharge G) (a := v) O hv
  have hFive : FiveVertices G = A := by ext u; simp [FiveVertices,A]
  have hb := r43c_ordinary_joint_budget G hc hS
  rw [hFive] at hb
  have hnon := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have h4 : 0 ≤ ∑ u ∈ degreeClass G 4, clmzCharge G u :=
    sum_nonneg (fun u _ => hnon u)
  have hc0 : (0:ℚ) ≤ (ActualClean G).card := by positivity
  have hcast : (O.card:ℚ)+D.card=A.card := by exact_mod_cast hcard
  have haq : (4:ℚ) ≤ A.card := by exact_mod_cast ha
  have hdq : (2:ℚ) ≤ D.card := by exact_mod_cast hd
  linarith

theorem r64c_refined_five_six_total (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (hgood : NearGoodFiveFive G)
    (ha : 4 ≤ (degreeClass G 5).card) (hd : 2 ≤ (PairedFive G).card) :
    edgesBetween G (degreeClass G 5) (degreeClass G 6) ≤
      2*((degreeClass G 5).card:ℤ)-((PairedFive G).card:ℤ) := by
  classical
  let A := degreeClass G 5
  let D := PairedFive G
  let O := A \ D
  have hDA : D ⊆ A := filter_subset _ _
  have hcard := card_sdiff_add_card_eq_card hDA
  change O.card+D.card=A.card at hcard
  have hsD := sum_le_sum (s := D) (fun v hv => by
    have h := r64c_five_six_point_bound hc hS hmin hgood (hDA hv)
    simpa [D,hv] using h)
  have hsO := sum_le_sum (s := O) (fun v hv =>
    r64c_isolated_six_bound hc hS hmin hgood ha hd hv)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hsD hsO
  have he := sum_sdiff (f := fun v => neighboursIn G (degreeClass G 6) v) hDA
  change (∑ v ∈ O, neighboursIn G (degreeClass G 6) v) +
    (∑ v ∈ D, neighboursIn G (degreeClass G 6) v) =
    edgesBetween G A (degreeClass G 6) at he
  change edgesBetween G A (degreeClass G 6) ≤ 2*(A.card:ℤ)-(D.card:ℤ)
  omega

/-- All adjacent-five cases are small except the two precise residues.
No numerical assumptions beyond the explicit good-neighbour input. -/
theorem r64c_adjacent_numeric_residue (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (hgood : NearGoodFiveFive G)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5) :
    Fintype.card V ≤ 14 ∨
      ((degreeClass G 5).card = 4 ∧ (PairedFive G).card = 4 ∧
        (degreeClass G 6).card = 5 ∧ (ActualClean G).card = 0) ∨
      ((degreeClass G 5).card = 5 ∧ (PairedFive G).card = 2 ∧
        3 ≤ (degreeClass G 6).card ∧ (degreeClass G 6).card ≤ 4 ∧
        (ActualClean G).card = 0) := by
  classical
  let A := degreeClass G 5
  let D := PairedFive G
  let W := degreeClass G 6
  let C := ActualClean G
  let J := edgesBetween G A W
  have hxy : ({x,y}:Finset V) ⊆ D := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_filter.mpr ⟨(mem_degreeClass G _ 5).2 hx,_,e,hy⟩
    · exact mem_filter.mpr ⟨(mem_degreeClass G _ 5).2 hy,_,e.symm,hx⟩
  have hd := card_le_card hxy
  rw [card_pair e.ne] at hd
  have hDA : D ⊆ A := filter_subset _ _
  have hdA := card_le_card hDA
  have ha := r63c_adjacent_five_count_le_five hc hS hmin hgood e hx hy
  change A.card ≤ 5 at ha
  have hb := (r63c_paired_charge_budget hc hS hmin hgood).1
  change A.card+D.card+4*C.card≤8 at hb
  obtain ⟨hAA,hev⟩ := r64c_paired_five_incidence hc hS hmin hgood
  change edgesBetween G A A = (D.card:ℤ) at hAA
  change Even D.card at hev
  obtain ⟨k,hk⟩ := hev
  have hJ := r64c_five_six_total_bound hc hS hmin hgood
  change J ≤ 3*(A.card:ℤ)-2*(D.card:ℤ) at hJ
  have hi := (r63c_min_five_joint_load hc hS hmin hgood).2
  change 4*(W.card:ℤ) ≤ J+16-2*(A.card:ℤ)+2*(C.card:ℤ)+2*edgesBetween G A A at hi
  rw [hAA] at hi
  have hn := r57c_min_five_order hc hS hmin
  change Fintype.card V = 2*A.card+2+W.card at hn
  by_cases hsmall : Fintype.card V ≤ 14
  · exact .inl hsmall
  right
  have ha4 : 4 ≤ A.card := by omega
  have hJ' := r64c_refined_five_six_total hc hS hmin hgood ha4 hd
  change J ≤ 2*(A.card:ℤ)-(D.card:ℤ) at hJ'
  change (A.card = 4 ∧ D.card = 4 ∧ W.card = 5 ∧ C.card = 0) ∨
    (A.card = 5 ∧ D.card = 2 ∧ 3 ≤ W.card ∧ W.card ≤ 4 ∧ C.card = 0)
  omega

end Main7A2
#print axioms Main7A2.r64c_isolated_six_bound
#print axioms Main7A2.r64c_refined_five_six_total
#print axioms Main7A2.r64c_adjacent_numeric_residue
