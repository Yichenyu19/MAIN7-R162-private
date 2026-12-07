import Main7A2.R58CIndependentLoadClosed
import Main7A2.AuditR82R66RetainedRows
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Independent five owners compete with the clean vertices for the
same two units of charge. In the equality case every owner is at 1/4. -/
theorem r59c_independent_clean_equality (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y) :
    4*(ActualClean G).card + (degreeClass G 5).card ≤ 8 ∧
      (4*(ActualClean G).card + (degreeClass G 5).card = 8 →
       ∀ v ∈ degreeClass G 5, clmzCharge G v = 1/4) := by
  classical
  let A := degreeClass G 5
  have hFive : FiveVertices G = A := by ext v; simp [FiveVertices,A]
  have hb := r43c_ordinary_joint_budget G hc hS
  rw [hFive] at hb
  have hnon := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have h4 : 0 ≤ ∑ v ∈ degreeClass G 4, clmzCharge G v :=
    sum_nonneg (fun v _ => hnon v)
  have hlo (v : V) (hv : v ∈ A) : (1/4:ℚ) ≤ clmzCharge G v :=
    r43c_ordinary_five_quarter hc hS ((mem_degreeClass G v 5).1 hv)
      (fun w e h => hind v w ((mem_degreeClass G v 5).1 hv) h e)
  have hh := sum_le_sum (s := A) hlo
  simp only [sum_const,nsmul_eq_mul] at hh
  have hq : 4*((ActualClean G).card:ℚ) + (A.card:ℚ) ≤ 8 := by linarith
  refine ⟨by exact_mod_cast hq,?_⟩
  intro he v hv
  change v ∈ A at hv
  have heq : 4*((ActualClean G).card:ℚ) + (A.card:ℚ) = 8 := by exact_mod_cast he
  have h := sum_le_sum (s := A.erase v) (fun w hw => hlo w (mem_erase.mp hw).2)
  simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hv] at h
  have hp := card_pos.mpr (show A.Nonempty from ⟨v,hv⟩)
  rw [Nat.cast_sub (by omega : 1 ≤ A.card)] at h
  norm_num at h
  have hsplit := sum_erase_add (f := clmzCharge G) (a := v) A hv
  linarith [hlo v hv]

/-- Joint incidence inequalities on the actual sets, with the
independent-five load bound supplied by R58C. -/
theorem r59c_independent_incidence_bounds (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y) :
    let A := degreeClass G 5
    let W := degreeClass G 6
    let Q := degreeClass G 7
    let R := W.filter (fun v => ∃ a ∈ A, G.Adj v a)
    edgesBetween G A W ≤ 2*(R.card:ℤ) ∧
    edgesBetween G W Q ≤ edgesBetween G A W + 8 - (A.card:ℤ) +
      ((ActualClean G).card:ℤ) ∧
    2*(W.card:ℤ) + (R.card:ℤ) ≤ edgesBetween G W Q ∧
    (R.card:ℤ) ≤ W.card := by
  classical
  dsimp only
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  let R := W.filter (fun v => ∃ a ∈ A, G.Adj v a)
  have hzero : edgesBetween G A A = 0 := by
    unfold edgesBetween
    apply sum_eq_zero
    intro v hv
    rw [r35c_neighboursIn_card]
    have he : A.filter (G.Adj v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact hind v u ((mem_degreeClass G v 5).1 hv)
        ((mem_degreeClass G u 5).1 (mem_filter.mp hu).1) (mem_filter.mp hu).2
    simp [he]
  have hpoint (v : V) (hv : v ∈ W) :
      neighboursIn G A v ≤ if ∃ a ∈ A, G.Adj v a then (2:ℤ) else 0 := by
    by_cases h : ∃ a ∈ A, G.Adj v a
    · simpa [h] using r58c_independent_six_load hc hS hmin hind v ((mem_degreeClass G v 6).1 hv)
    · have he : A.filter (G.Adj v) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        exact h ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2⟩
      rw [r35c_neighboursIn_card,he]
      simp [h]
  have hs := sum_le_sum (s := W) hpoint
  rw [← sum_filter,sum_const,nsmul_eq_mul] at hs
  change edgesBetween G W A ≤ (R.card:ℤ)*2 at hs
  rw [edgesBetween_comm G W A] at hs
  have hcap := r57c_min_five_joint_incidence hc hS hmin
  change edgesBetween G W Q ≤ edgesBetween G A W + 8 - (A.card:ℤ) + _ + edgesBetween G A A at hcap
  rw [hzero,add_zero] at hcap
  have hlo := r57c_six_full_incidence hc hmin
  change 2*(W.card:ℤ) + (R.card:ℤ) ≤ edgesBetween G W Q at hlo
  have hr : (R.card:ℤ) ≤ W.card := by exact_mod_cast card_filter_le W _
  exact ⟨by rw [mul_comm]; exact hs,hcap,hlo,hr⟩

/-- At equality the six-six internal incidence equals the number of
six vertices, hence the number of six vertices is even. -/
theorem r59c_independent_six_equality (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y)
    (heq : ((degreeClass G 6).card:ℤ) = 8 - ((degreeClass G 5).card:ℤ) +
      ((ActualClean G).card:ℤ)) :
    Even (degreeClass G 6).card ∧
      edgesBetween G (degreeClass G 5) (degreeClass G 6) = 2*((degreeClass G 6).card:ℤ) ∧
      edgesBetween G (degreeClass G 6) (degreeClass G 7) = 3*((degreeClass G 6).card:ℤ) := by
  classical
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  let R := W.filter (fun v => ∃ a ∈ A, G.Adj v a)
  obtain ⟨hJ,hI,hl,hr⟩ := r59c_independent_incidence_bounds hc hS hmin hind
  change edgesBetween G A W ≤ 2*(R.card:ℤ) at hJ
  change edgesBetween G W Q ≤ edgesBetween G A W + 8 - (A.card:ℤ) + _ at hI
  change 2*(W.card:ℤ) + (R.card:ℤ) ≤ edgesBetween G W Q at hl
  change (R.card:ℤ) ≤ W.card at hr
  change (W.card:ℤ) = 8 - (A.card:ℤ) + (ActualClean G).card at heq
  have hJ' : edgesBetween G A W = 2*(W.card:ℤ) := by omega
  have hI' : edgesBetween G W Q = 3*(W.card:ℤ) := by omega
  have hp : edgesBetween G W A + edgesBetween G W W + edgesBetween G W Q = 6*(W.card:ℤ) := by
    unfold edgesBetween
    rw [← sum_add_distrib,← sum_add_distrib]
    calc
      _ = ∑ _v ∈ W, (6:ℤ) := by
        apply sum_congr rfl
        intro v hv
        have h := r57c_min_five_partition hc hmin v
        rw [(mem_degreeClass G v 6).1 hv] at h
        exact h
      _ = _ := by simp [mul_comm]
  rw [edgesBetween_comm G W A,hJ',hI'] at hp
  have hW : edgesBetween G W W = (W.card:ℤ) := by omega
  have hEven := Main7A2.sum_neighboursIn_eq_two_induced_edges G W
  change edgesBetween G W W = _ at hEven
  refine ⟨?_,hJ',hI'⟩
  refine ⟨((G.induce (↑W : Set V)).edgeFinset.card),?_⟩
  change W.card = _
  omega

/-- Saturated charge equality leaves no five-six incidence. -/
theorem r59c_independent_equality_no_marked (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y)
    (heq : 4*(ActualClean G).card + (degreeClass G 5).card = 8) :
    edgesBetween G (degreeClass G 5) (degreeClass G 6) = 0 := by
  classical
  have h := (r59c_independent_clean_equality hc hS hind).2 heq
  unfold edgesBetween
  apply sum_eq_zero
  intro v hv
  have hv5 := (mem_degreeClass G v 5).1 hv
  obtain ⟨hf,_⟩ := r58c_quarter_owner_saturated hc hS hmin hv5
    (fun w e hw => hind v w hv5 hw e) (h v hv)
  have hpart := r68_five_six_full_partition hc hv5
    (fun w _ h => by have := hmin w; omega)
    (fun w e h => hind v w hv5 h e)
  rw [r35c_neighboursIn_card]
  have he : (degreeClass G 6).filter (G.Adj v) =
      (G.neighborFinset v).filter (fun w => G.degree w = 6) := by
    ext w
    simp only [mem_filter,mem_degreeClass,SimpleGraph.mem_neighborFinset]
    tauto
  rw [he]
  omega

/-- Apart from the six-owner case, the independent branch of the
manuscript's matching dichotomy is completely determined. -/
theorem r59c_independent_dichotomy_except_six (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y) :
    Fintype.card V ≤ 14 ∨ (degreeClass G 6).card = 0 ∨
      ((degreeClass G 5).card = 6 ∧ 1 ≤ (degreeClass G 6).card ∧
        (degreeClass G 6).card ≤ 2 ∧ (ActualClean G).card = 0) := by
  classical
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Z := ActualClean G
  have hb := (r59c_independent_clean_equality hc hS hind).1
  have hw := r58c_independent_six_count hc hS hmin hind
  have hn := r57c_min_five_order hc hS hmin
  have hz := (r51c_min_five_profile G hc hS hmin).2.1
  change 4*Z.card+A.card ≤ 8 at hb
  change (W.card:ℤ) ≤ 8-(A.card:ℤ)+(Z.card:ℤ) at hw
  change Fintype.card V = 2*A.card+2+W.card at hn
  change Z.card ≤ 1 at hz
  by_cases hn14 : Fintype.card V ≤ 14
  · exact .inl hn14
  right
  by_cases hw0 : W.card = 0
  · exact .inl hw0
  right
  have ha4 : A.card ≠ 4 := by
    intro ha
    have hc1 : Z.card = 1 := by omega
    have hj := r59c_independent_equality_no_marked hc hS hmin hind (by change 4*Z.card+A.card=8; omega)
    obtain ⟨_,hi,hl,_⟩ := r59c_independent_incidence_bounds hc hS hmin hind
    dsimp [A,W,Z] at ha hc1 hj hb hw hn hz hn14 hw0
    omega
  have ha5 : A.card ≠ 5 := by
    intro ha
    have hw3 : W.card = 3 := by omega
    have hev := (r59c_independent_six_equality hc hS hmin hind (by change (W.card:ℤ) = 8-(A.card:ℤ)+(Z.card:ℤ); omega)).1
    rw [hw3] at hev
    exact (by decide : ¬ Even (3:ℕ)) hev
  have ha7 : A.card ≠ 7 := by
    intro ha
    have hw1 : W.card = 1 := by omega
    have hev := (r59c_independent_six_equality hc hS hmin hind (by change (W.card:ℤ) = 8-(A.card:ℤ)+(Z.card:ℤ); omega)).1
    rw [hw1] at hev
    exact (by decide : ¬ Even (1:ℕ)) hev
  change A.card = 6 ∧ 1 ≤ W.card ∧ W.card ≤ 2 ∧ Z.card = 0
  omega

end Main7A2
#print axioms Main7A2.r59c_independent_clean_equality
#print axioms Main7A2.r59c_independent_incidence_bounds
#print axioms Main7A2.r59c_independent_six_equality
#print axioms Main7A2.r59c_independent_equality_no_marked
#print axioms Main7A2.r59c_independent_dichotomy_except_six
