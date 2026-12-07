import Main7A2.R35CC5TerminalGate
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem r36c_clean_multiplicity (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y : V} (hx : G.degree x = 3) (hy : y ∈ clmzC G) (e : G.Adj x y) :
    neighboursIn G (clmzC G) x + 1 ≤ neighboursIn G (ActualClean G) y := by
  classical
  obtain ⟨u,s,hu,hs,eu,f⟩ := r34c_all_C5 hc hS y hy
  have hy7 := ((mem_clmzC G y).1 hy).1
  have hsu : s ≠ u := by intro h; rw [h,hu] at hs; omega
  have hp := special_lowHits_pair hc eu hu hy7 (by omega) hsu f
  have hm := (mem_lowHits G y x).2 ⟨e.symm,by omega⟩
  rw [hp] at hm
  simp only [mem_insert,mem_singleton] at hm
  have he : x = u := hm.resolve_right (fun h => by rw [h,hs] at hx; omega)
  subst u
  have h := C5_clean_ge_cubic_multiplicity hc e hx hy hs f
  have hset : (clmzC G).filter (G.Adj x) =
      (G.neighborFinset x).filter (fun w => w ∈ clmzC G) := by
    ext w
    simp only [mem_filter,SimpleGraph.mem_neighborFinset]
    tauto
  rw [r35c_neighboursIn_card,r35c_neighboursIn_card,hset]
  exact_mod_cast h

/-- Every owner pays quadratically in its actual number of C neighbours.
This is an incidence inequality, not an extra structural hypothesis. -/
theorem r36c_owner_clean_quadratic (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    (∑ x ∈ degreeClass G 3,
      neighboursIn G (clmzC G) x * (neighboursIn G (clmzC G) x + 1)) ≤
      edgesBetween G (clmzC G) (ActualClean G) := by
  classical
  let X := degreeClass G 3
  let C := clmzC G
  let a (x : V) := neighboursIn G C x
  let b (y : V) := neighboursIn G (ActualClean G) y
  have hrow (x : V) (hx : x ∈ X) :
      a x * (a x + 1) ≤ ∑ y ∈ C, if G.Adj x y then b y else 0 := by
    rw [← sum_filter]
    have h := sum_le_sum (s := C.filter (G.Adj x)) (fun y hy =>
      r36c_clean_multiplicity G hc hS ((mem_degreeClass G x 3).1 hx)
        (mem_filter.mp hy).1 (mem_filter.mp hy).2)
    have he : a x = ((C.filter (G.Adj x)).card : ℤ) := r35c_neighboursIn_card G C x
    change (∑ _y ∈ C.filter (G.Adj x), (a x + 1)) ≤ _ at h
    simp only [sum_const,nsmul_eq_mul] at h
    rw [← he] at h
    exact h
  have h := sum_le_sum (s := X) hrow
  rw [sum_comm (s := X) (t := C)] at h
  have hcol (y : V) (hy : y ∈ C) :
      (∑ x ∈ X, if G.Adj x y then b y else 0) = b y := by
    have he : (X.filter (fun x => G.Adj x y)) = X.filter (G.Adj y) := by
      ext x
      simp only [mem_filter]
      exact and_congr_right (fun _ => ⟨fun e => e.symm,fun e => e.symm⟩)
    rw [← sum_filter,he,sum_const,nsmul_eq_mul]
    have h1 := r35c_C_cubic_incidence G hc hS hy
    rw [r35c_neighboursIn_card] at h1
    rw [h1,one_mul]
  rw [sum_congr rfl hcol] at h
  exact h

theorem r36c_C_clean_edges_cap :
    edgesBetween G (clmzC G) (ActualClean G) ≤ 7*((ActualClean G).card : ℤ) := by
  classical
  rw [edgesBetween_comm G]
  unfold edgesBetween
  calc
    _ ≤ ∑ w ∈ ActualClean G, (7 : ℤ) := by
      apply sum_le_sum
      intro w hw
      have hw7 := (mem_filter.mp hw).2.1
      have hsub : (clmzC G).filter (G.Adj w) ⊆ G.neighborFinset w := by
        intro y hy
        exact (G.mem_neighborFinset w y).2 (mem_filter.mp hy).2
      have h := card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree,hw7] at h
      rw [r35c_neighboursIn_card]
      omega
    _ = _ := by simp [mul_comm]

theorem r36c_C_owner_sum (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    (∑ x ∈ degreeClass G 3, neighboursIn G (clmzC G) x) = ((clmzC G).card : ℤ) := by
  change edgesBetween G (degreeClass G 3) (clmzC G) = _
  rw [edgesBetween_comm G]
  unfold edgesBetween
  rw [sum_congr rfl (fun y hy => r35c_C_cubic_incidence G hc hS hy)]
  simp

theorem r36c_C_clean_linear (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    4*((clmzC G).card : ℤ) - 2*((degreeClass G 3).card : ℤ) ≤
      7*((ActualClean G).card : ℤ) ∧
    6*((clmzC G).card : ℤ) - 6*((degreeClass G 3).card : ℤ) ≤
      7*((ActualClean G).card : ℤ) := by
  classical
  let X := degreeClass G 3
  let a (x : V) := neighboursIn G (clmzC G) x
  have hb := (r36c_owner_clean_quadratic G hc hS).trans (r36c_C_clean_edges_cap G)
  have ha : (∑ x ∈ X, a x) = ((clmzC G).card : ℤ) := r36c_C_owner_sum G hc hS
  have hnum (x : V) (hx : x ∈ X) : 0 ≤ a x ∧ a x ≤ 3 := by
    have hs : (clmzC G).filter (G.Adj x) ⊆ G.neighborFinset x := by
      intro y hy
      exact (G.mem_neighborFinset x y).2 (mem_filter.mp hy).2
    have h := card_le_card hs
    rw [SimpleGraph.card_neighborFinset_eq_degree, (mem_degreeClass G x 3).1 hx] at h
    dsimp [a]
    rw [r35c_neighboursIn_card]
    omega
  have hl := sum_le_sum (s := X) (fun x hx => show 4*a x-2 ≤ a x*(a x+1) from by
    obtain ⟨h1,h2⟩ := hnum x hx
    interval_cases h : a x <;> norm_num)
  have hr := sum_le_sum (s := X) (fun x hx => show 6*a x-6 ≤ a x*(a x+1) from by
    obtain ⟨h1,h2⟩ := hnum x hx
    interval_cases h : a x <;> norm_num)
  simp only [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,ha] at hl hr
  change (∑ x ∈ X, a x*(a x+1)) ≤ _ at hb
  constructor <;> dsimp [X] at hl hr hb <;> omega

/-- Four clean points force exactly eight C centres, four cubics,
and no private-five receivers, without reverse-owner uniqueness. -/
theorem r36c_four_clean_exact (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hC : (clmzC G).Nonempty) (hz : (ActualClean G).card = 4) :
    (clmzC G).card = 8 ∧ (degreeClass G 3).card = 4 ∧
      (ActualFiveReceivers G).card = 0 := by
  have hpay := r34c_C5_budget G hc hS hC
  have hslot := r35c_C5_joint_actual G hc hS hC
  obtain ⟨h1,h2⟩ := r36c_C_clean_linear G hc hS
  omega

end Main7A2
#print axioms Main7A2.r36c_clean_multiplicity
#print axioms Main7A2.r36c_owner_clean_quadratic
#print axioms Main7A2.r36c_C_clean_linear
#print axioms Main7A2.r36c_four_clean_exact
