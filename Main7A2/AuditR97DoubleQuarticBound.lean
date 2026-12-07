import Main7A2.AuditR97QuarticIncidence
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r97_double_quartic_row (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {v : V} (hv : G.degree v = 4) :
    neighboursIn G (DoubleFull G) v ≤ 2 := by
  classical
  have hf := r94_quartic_full_card hc hS hv
  let B := (fullNeighbours G v).filter (fun w => ∃ z, z ≠ v ∧ G.Adj w z ∧ G.degree z ≤ 4)
  have hB : B.card ≤ 2 := r46c_four_strong_bad_count hc hv hf
  have hsub : (DoubleFull G).filter (G.Adj v) ⊆ B := by
    intro w hw
    obtain ⟨hwD,e⟩ := mem_filter.mp hw
    have hw7 := (mem_degreeClass G w 7).1 (mem_filter.mp hwD).1
    obtain ⟨h2,_,_,hall⟩ := r97_double_exact hc hS hwD
    obtain ⟨z,hz,hzn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({v}:Finset V).card < (lowHits G w).card by simp [h2])
    have hne : z ≠ v := fun h => hzn (by simp [h])
    exact mem_filter.mpr ⟨(mem_fullNeighbours G v w).2 ⟨e,hw7⟩,z,hne,
      ((mem_lowHits G w z).1 hz).1,by rw [hall z hz]⟩
  have h := card_le_card hsub
  rw [r35c_neighboursIn_card]
  exact_mod_cast (show ((DoubleFull G).filter (G.Adj v)).card ≤ 2 by omega)

theorem r97_double_support_two_quartics (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {w : V} (hw : w ∈ DoubleFull G) : neighboursIn G (degreeClass G 4) w = 2 := by
  classical
  obtain ⟨h2,_,_,hall⟩ := r97_double_exact hc hS hw
  have he : (degreeClass G 4).filter (G.Adj w) = lowHits G w := by
    ext v
    constructor
    · intro hv
      obtain ⟨hv,e⟩ := mem_filter.mp hv
      exact (mem_lowHits G w v).2 ⟨e,by have := (mem_degreeClass G v 4).1 hv; omega⟩
    · intro hv
      exact mem_filter.mpr ⟨(mem_degreeClass G v 4).2 (hall v hv),((mem_lowHits G w v).1 hv).1⟩
  rw [r35c_neighboursIn_card,he,h2]
  norm_num

theorem r97_double_quartic_count (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    (DoubleFull G).card ≤ (degreeClass G 4).card := by
  classical
  let A := degreeClass G 4
  let T := DoubleFull G
  have h1 := sum_le_sum (s := A) (fun v hv => r97_double_quartic_row hc hS ((mem_degreeClass G v 4).1 hv))
  simp only [sum_const,nsmul_eq_mul] at h1
  change edgesBetween G A T ≤ (A.card:ℤ)*2 at h1
  have h2 : edgesBetween G T A = (T.card:ℤ)*2 := by
    unfold edgesBetween
    have hp (v : V) (hv : v ∈ T) : neighboursIn G A v = 2 :=
      r97_double_support_two_quartics hc hS hv
    rw [sum_congr rfl hp]
    simp [nsmul_eq_mul]
  have he := edgesBetween_comm G A T
  change T.card ≤ A.card
  omega

theorem r97_quartic_boundary_even (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    Even ((PrivateQuarticSupports G).card + (MixedOwned G).card) ∧
    2*(degreeClass G 4).card ≤ (PrivateQuarticSupports G).card + (MixedOwned G).card ∧
    (PrivateQuarticSupports G).card + (MixedOwned G).card ≠ 2 := by
  classical
  have h := r97_quartic_incidence hc hS
  have ht := r97_double_quartic_count hc hS
  have hp : Even ((PrivateQuarticSupports G).card + (MixedOwned G).card) := by
    refine ⟨2*(degreeClass G 4).card - (DoubleFull G).card,?_⟩
    omega
  refine ⟨hp,by omega,?_⟩
  intro he
  have hT : (DoubleFull G).card = 1 := by omega
  have hA : (degreeClass G 4).card = 1 := by omega
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (DoubleFull G).card by omega)
  have hh := r97_double_support_two_quartics hc hS hw
  rw [r35c_neighboursIn_card] at hh
  have hcap := card_filter_le (degreeClass G 4) (G.Adj w)
  omega

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r97_double_quartic_row
#print axioms Main7A2.AuditSpecial.MarkedBudget.r97_double_support_two_quartics
#print axioms Main7A2.AuditSpecial.MarkedBudget.r97_double_quartic_count
#print axioms Main7A2.AuditSpecial.MarkedBudget.r97_quartic_boundary_even
