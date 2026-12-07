import Main7A2.R63CPairedChargeBudget
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- At most eight full vertices suffice to eliminate every triple
five-load, irrespective of edges among the five vertices. -/
theorem r63c_six_load_of_small_full (hc : SevenCritical G)
    (hQ : (degreeClass G 7).card ≤ 8)
    (s : V) (hs : G.degree s = 6) :
    neighboursIn G (degreeClass G 5) s ≤ 2 := by
  classical
  rw [r35c_neighboursIn_card]
  by_contra hn
  let A := (degreeClass G 5).filter (G.Adj s)
  have hA : 3 ≤ A.card := by change ¬ (A.card:ℤ) ≤ 2 at hn; omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨y,hy,hyn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x}:Finset V).card < A.card by simp; omega)
  have hyx : y ≠ x := fun h => hyn (by simp [h])
  obtain ⟨z,hz,hzn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y}:Finset V).card < A.card by rw [card_pair hyx.symm]; omega)
  have hzx : z ≠ x := fun h => hzn (by simp [h])
  have hzy : z ≠ y := fun h => hzn (by simp [h])
  have h := r63c_triple_six_nine_full_general hc hs
    ((mem_degreeClass G x 5).1 (mem_filter.mp hx).1)
    ((mem_degreeClass G y 5).1 (mem_filter.mp hy).1)
    ((mem_degreeClass G z 5).1 (mem_filter.mp hz).1)
    (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2
    hyx.symm hzx.symm hzy.symm
  omega


/-- Combining both branches gives the actual load bound, with only
the explicitly isolated original five-five good-neighbour input. -/
theorem r63c_min_five_six_load (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (hgood : NearGoodFiveFive G)
    (s : V) (hs : G.degree s = 6) :
    neighboursIn G (degreeClass G 5) s ≤ 2 := by
  classical
  by_cases hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y
  · exact r58c_independent_six_load hc hS hmin hind s hs
  push_neg at hind
  obtain ⟨x,y,hx,hy,e⟩ := hind
  have ha := r63c_adjacent_five_count_le_five hc hS hmin hgood e hx hy
  have hQ := (r51c_min_five_profile G hc hS hmin).1
  have hFive : FiveVertices G = degreeClass G 5 := by ext v; simp [FiveVertices]
  rw [hFive] at hQ
  exact r63c_six_load_of_small_full hc (by omega) s hs

/-- General incidence bound, retaining the actual five-five incidence. -/
theorem r63c_min_five_joint_load (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (hgood : NearGoodFiveFive G) :
    let A := degreeClass G 5
    let W := degreeClass G 6
    let R := W.filter (fun v => ∃ a ∈ A, G.Adj v a)
    edgesBetween G A W ≤ 2*(R.card:ℤ) ∧
      4*(W.card:ℤ) ≤ edgesBetween G A W + 16 - 2*(A.card:ℤ) +
        2*((ActualClean G).card:ℤ) + 2*edgesBetween G A A := by
  classical
  dsimp only
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  let R := W.filter (fun v => ∃ a ∈ A, G.Adj v a)
  have hpoint (v : V) (hv : v ∈ W) :
      neighboursIn G A v ≤ if ∃ a ∈ A, G.Adj v a then (2:ℤ) else 0 := by
    by_cases h : ∃ a ∈ A, G.Adj v a
    · simpa [h] using r63c_min_five_six_load hc hS hmin hgood v ((mem_degreeClass G v 6).1 hv)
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
  have hlo := r57c_six_full_incidence hc hmin
  change 2*(W.card:ℤ) + (R.card:ℤ) ≤ edgesBetween G W Q at hlo
  change edgesBetween G A W ≤ 2*(R.card:ℤ) ∧
    4*(W.card:ℤ) ≤ edgesBetween G A W + 16 - 2*(A.card:ℤ) +
      2*((ActualClean G).card:ℤ) + 2*edgesBetween G A A
  exact ⟨by omega,by omega⟩

end Main7A2
#print axioms Main7A2.r63c_six_load_of_small_full
#print axioms Main7A2.r63c_min_five_six_load
#print axioms Main7A2.r63c_min_five_joint_load
