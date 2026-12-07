import Main7A2.R58CTripleSixUnion
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Equality in the independent-owner quarter-unit margin forces
all five physical supports to be saturated. -/
theorem r58c_quarter_owner_saturated (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    {v : V} (hv : G.degree v = 5)
    (hind : ∀ w, G.Adj v w → G.degree w ≠ 5)
    (hquarter : clmzCharge G v = 1/4) :
    (fullNeighbours G v).card = 5 ∧
      ∀ w ∈ fullNeighbours G v, (lowHits G w).card = 4 := by
  classical
  have hC := r67_C_empty_low_excess hc hS
  have hn4 (w : V) (_ : G.Adj v w) : G.degree w ≠ 4 := by
    have h := hmin w
    omega
  have hl := r68_independent_five_charge_levels hc hC hv hn4 hind
  dsimp only at hl
  have hfull : (fullNeighbours G v).card = 5 := by
    rcases hl with h | h | h
    · exact h.1
    · linarith [h.2]
    · linarith [h.2]
  have hid := r43c_ordinary_five_identity hc hS hv hn4
  rw [hquarter,hfull] at hid
  have hg : (0:ℚ) ≤ (GoodFiveSlots G v).card := by positivity
  have hm : (0:ℚ) ≤ (MidFiveSlots G v).card := by positivity
  have hp : (0:ℚ) ≤ (PNeighbours G v).card := by positivity
  have hg0 : (GoodFiveSlots G v).card = 0 := by
    have h : ((GoodFiveSlots G v).card:ℚ) = 0 := by linarith
    exact_mod_cast h
  have hm0 : (MidFiveSlots G v).card = 0 := by
    have h : ((MidFiveSlots G v).card:ℚ) = 0 := by linarith
    exact_mod_cast h
  refine ⟨hfull,?_⟩
  intro w hw
  obtain ⟨e,hw7⟩ := (mem_fullNeighbours G v w).1 hw
  have hcap := full_lowHits_bound G hc hw7 e.symm
  have hnC : w ∉ clmzC G := by rw [hC]; simp
  have h2 : ¬ (lowHits G w).card ≤ 2 := by
    intro h
    have hmem : w ∈ GoodFiveSlots G v := mem_filter.mpr ⟨hw,h,hnC⟩
    have hh := card_pos.mpr (show (GoodFiveSlots G v).Nonempty from ⟨w,hmem⟩)
    omega
  have h3 : (lowHits G w).card ≠ 3 := by
    intro h
    have hmem : w ∈ MidFiveSlots G v := mem_filter.mpr ⟨hw,h,hnC⟩
    have hh := card_pos.mpr (show (MidFiveSlots G v).Nonempty from ⟨w,hmem⟩)
    omega
  omega

/-- A2 min-five independent branch: no six-vertex has three
five-neighbours. The verified K4,5 exclusion closes the equality
case without a general Kierstead-path or near-tight good-neighbour
input. -/
theorem r58c_independent_triple_six_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y)
    {s x y z : V} (hs : G.degree s = 6)
    (hx : G.degree x = 5) (hy : G.degree y = 5) (hz : G.degree z = 5)
    (ex : G.Adj s x) (ey : G.Adj s y) (ez : G.Adj s z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  classical
  let A := degreeClass G 5
  let X : Finset V := {x,y,z}
  let O := A \ X
  have hX : X.card = 3 := by simp [X,hxy,hxz,hyz]
  have hXA : X ⊆ A := by
    intro v hv
    simp only [X,mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> apply (mem_degreeClass G _ 5).2 <;> assumption
  have hXv (v : V) (hv : v ∈ X) : G.Adj s v := by
    simp only [X,mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hQ := r58c_triple_six_nine_full hc hmin hind hs hx hy hz ex ey ez hxy hxz hyz
  have hqa := (r51c_min_five_profile G hc hS hmin).1
  have hFive : FiveVertices G = A := by ext v; simp [FiveVertices,A]
  rw [hFive] at hqa
  have hA7 : 7 ≤ A.card := by omega
  have hO := card_sdiff_add_card_eq_card hXA
  change O.card + X.card = A.card at hO
  have hO4 : 4 ≤ O.card := by omega
  have hC := r67_C_empty_low_excess hc hS
  have hn4 (v w : V) (_ : G.Adj v w) : G.degree w ≠ 4 := by
    have h := hmin w
    omega
  have hn5 (v : V) (hv : v ∈ A) (w : V) (ev : G.Adj v w) : G.degree w ≠ 5 :=
    fun h => hind v w ((mem_degreeClass G v 5).1 hv) h ev
  have hmark (v : V) (hv : v ∈ X) : (1/3:ℚ) ≤ clmzCharge G v := by
    have hv5 := (mem_degreeClass G v 5).1 (hXA hv)
    have hpart := r68_five_six_full_partition hc hv5 (hn4 v) (hn5 v (hXA hv))
    have hsM : s ∈ (G.neighborFinset v).filter (fun w => G.degree w = 6) :=
      mem_filter.mpr ⟨(G.mem_neighborFinset v s).2 (hXv v hv).symm,hs⟩
    have hpos := card_pos.mpr (show ((G.neighborFinset v).filter (fun w => G.degree w = 6)).Nonempty from ⟨s,hsM⟩)
    have hl := r68_independent_five_charge_levels hc hC hv5 (hn4 v) (hn5 v (hXA hv))
    dsimp only at hl
    rcases hl with h | h | h
    · omega
    · exact h.2
    · linarith [h.2]
  have hout (v : V) (hv : v ∈ O) : (1/4:ℚ) ≤ clmzCharge G v :=
    r68_independent_five_ge_quarter hc hC ((mem_degreeClass G v 5).1 (mem_sdiff.mp hv).1)
      (hn5 v (mem_sdiff.mp hv).1)
  have hsX := sum_le_sum (s := X) hmark
  have hsO := sum_le_sum (s := O) hout
  simp only [sum_const,nsmul_eq_mul,hX] at hsX
  simp only [sum_const,nsmul_eq_mul] at hsO
  have hnon := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have hu := sum_le_sum_of_subset_of_nonneg (f := clmzCharge G) (subset_univ A)
    (fun v _ _ => hnon v)
  rw [clmzCharge_total] at hu
  have he := r51c_excess_two G hc hS
  have hE := defectSum_eq G
  unfold edgeCount vertexCount at hE
  have hT : (2:ℚ) * G.edgeFinset.card - 6 * Fintype.card V = 2 := by
    exact_mod_cast (show 2*(G.edgeFinset.card:ℤ)-6*(Fintype.card V:ℤ)=2 by omega)
  rw [hT] at hu
  have hsplit := sum_sdiff (f := clmzCharge G) hXA
  change (∑ v ∈ O, clmzCharge G v) + (∑ v ∈ X, clmzCharge G v) = ∑ v ∈ A, clmzCharge G v at hsplit
  have hO4q : (4:ℚ) ≤ O.card := by exact_mod_cast hO4
  have hOeq : O.card = 4 := by
    have h : (O.card:ℚ) = 4 := by linarith
    exact_mod_cast h
  have hOsum : (∑ v ∈ O, clmzCharge G v) ≤ 1 := by linarith
  have hOquarter (v : V) (hv : v ∈ O) : clmzCharge G v = 1/4 := by
    have hh := sum_le_sum (s := O.erase v) (fun w hw => hout w (mem_erase.mp hw).2)
    simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hv,hOeq] at hh
    have hsplit' := sum_erase_add (f := clmzCharge G) (a := v) O hv
    norm_num at hh
    linarith [hout v hv]
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < O.card by omega)
  have hv5 := (mem_degreeClass G v 5).1 (mem_sdiff.mp hv).1
  obtain ⟨hY,hSat⟩ := r58c_quarter_owner_saturated hc hS hmin hv5
    (hn5 v (mem_sdiff.mp hv).1) (hOquarter v hv)
  let Y := fullNeighbours G v
  have hOsub : O ⊆ A := fun w hw => (mem_sdiff.mp hw).1
  have hYsub : Y ⊆ degreeClass G 7 := fun w hw =>
    (mem_degreeClass G w 7).2 ((mem_fullNeighbours G v w).1 hw).2
  apply r56c_no_K45 hc O hOsub Y hYsub hOeq hY
  intro a ha w hw
  have hsub : lowHits G w ⊆ O := by
    intro u hu'
    obtain ⟨ewu,hu5⟩ := (mem_lowHits G w u).1 hu'
    have hu'5 : G.degree u = 5 := by have h := hmin u; omega
    refine mem_sdiff.mpr ⟨(mem_degreeClass G u 5).2 hu'5,?_⟩
    intro huX
    have hw7 := ((mem_fullNeighbours G v w).1 hw).2
    have hwU : w ∈ fullNeighbours G u := (mem_fullNeighbours G u w).2 ⟨ewu.symm,hw7⟩
    have h := r64_saturated_five_all_full hc hu'5 hwU (by rw [hSat w hw])
      s (hXv u huX).symm
    omega
  have hEq : lowHits G w = O := eq_of_subset_of_card_le hsub (by rw [hOeq,hSat w hw])
  exact ((mem_lowHits G w a).1 (hEq.symm ▸ ha)).1.symm

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r58c_quarter_owner_saturated
#print axioms Main7A2.AuditSpecial.r58c_independent_triple_six_impossible
