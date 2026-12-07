import Main7A2.R58CTripleSixIndependentClosed
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The load premise of the R57C independent incidence bound is
discharged by actual triple-owner restoration and saturation. -/
theorem r58c_independent_six_load (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y)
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
  exact r58c_independent_triple_six_impossible hc hS hmin hind hs
    ((mem_degreeClass G x 5).1 (mem_filter.mp hx).1)
    ((mem_degreeClass G y 5).1 (mem_filter.mp hy).1)
    ((mem_degreeClass G z 5).1 (mem_filter.mp hz).1)
    (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2
    hyx.symm hzx.symm hzy.symm

theorem r58c_independent_six_count (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y) :
    ((degreeClass G 6).card:ℤ) ≤ 8 - ((degreeClass G 5).card:ℤ) + ((ActualClean G).card:ℤ) :=
  r57c_independent_six_count_of_load hc hS hmin hind
    (r58c_independent_six_load hc hS hmin hind)

/-- First numerical consequence: at most six independent five
owners implies n <= 17, with all incidence inputs discharged. -/
theorem r58c_independent_small_order_bound (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y) :
    Fintype.card V ≤ (degreeClass G 5).card + 11 := by
  classical
  have hw := r58c_independent_six_count hc hS hmin hind
  have hn := r57c_min_five_order hc hS hmin
  have hz := (r51c_min_five_profile G hc hS hmin).2.1
  omega

end Main7A2
#print axioms Main7A2.r58c_independent_six_load
#print axioms Main7A2.r58c_independent_six_count
#print axioms Main7A2.r58c_independent_small_order_bound
