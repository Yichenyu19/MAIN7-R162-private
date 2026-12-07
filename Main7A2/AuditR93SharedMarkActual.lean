import Main7A2.AuditR93SharedMarkBudget
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem pure_zero_actual (s : V) :
    PureZero G s = (ActualClean G).filter (G.Adj s) := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨hpe,hj⟩ := mem_filter.mp hv
    obtain ⟨hp,e⟩ := mem_filter.mp hpe
    obtain ⟨h7,hl⟩ := mem_filter.mp hp
    have h := lowHits_split (G := G) v
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_degreeClass G v 7).1 h7,by omega⟩,e⟩
  · intro hv
    obtain ⟨hc,e⟩ := mem_filter.mp hv
    obtain ⟨_,h7,h0⟩ := mem_filter.mp hc
    have h := lowHits_split (G := G) v
    have hj : 0 ≤ neighboursIn G (FiveVertices G) v := by rw [r35c_neighboursIn_card]; positivity
    have hl : 0 ≤ neighboursIn G (Low G) v := by rw [r35c_neighboursIn_card]; positivity
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_degreeClass G v 7).2 h7,by omega⟩,e⟩,by omega⟩

theorem pure_one_actual (hc : SevenCritical G) (s : V) :
    PureOne G s = (ActualFiveReceivers G).filter (G.Adj s) := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨hpe,hj⟩ := mem_filter.mp hv
    obtain ⟨hp,e⟩ := mem_filter.mp hpe
    obtain ⟨h7,hl⟩ := mem_filter.mp hp
    have h := lowHits_split (G := G) v
    have hcard : (lowHits G v).card = 1 := by omega
    rw [r35c_neighboursIn_card] at hj
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((FiveVertices G).filter (G.Adj v)).card by omega)
    obtain ⟨hx5,evx⟩ := mem_filter.mp hx
    have h5 := (mem_filter.mp hx5).2
    have hf := (mem_fullNeighbours G x v).2 ⟨evx.symm,(mem_degreeClass G v 7).1 h7⟩
    exact mem_filter.mpr ⟨(five_receiver_iff_one_on_edge hc h5 hf).2 hcard,e⟩
  · intro hv
    obtain ⟨hr,e⟩ := mem_filter.mp hv
    obtain ⟨_,h7,x,hx,hL⟩ := mem_filter.mp hr
    have h := lowHits_split (G := G) v
    rw [hL,card_singleton] at h
    have hj := private_five_unique_owner hr
    have hj' : neighboursIn G (FiveVertices G) v = 1 := by rw [r35c_neighboursIn_card,hj]; norm_num
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_degreeClass G v 7).2 h7,by omega⟩,e⟩,hj'⟩

/-- The manuscript shared-mark inequality, with exact actual
clean and private-five counts and the maximum of the two root losses. -/
theorem shared_mark_actual_budget (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s x y : V} (hs : G.degree s = 6) (hx : G.degree x = 5)
    (hy : G.degree y = 5) (hxy : x ≠ y) (ex : G.Adj s x) (ey : G.Adj s y)
    (howners : neighboursIn G (FiveVertices G) s = 2) :
    6 - ((FiveVertices G).card:ℤ) -
      (((FiveVertices G).card:ℤ)-2)*(Slack G s -
        max ((CrossTargets G s x).card:ℤ) ((CrossTargets G s y).card:ℤ)) +
      2*neighboursIn G (DoubleFull G) s +
      ((CrossTargets G s x).card:ℤ) + ((CrossTargets G s y).card:ℤ) ≤
      neighboursIn G (ActualFiveReceivers G) s + 2*neighboursIn G (ActualClean G) s := by
  classical
  simp only [r35c_neighboursIn_card]
  by_cases h : ((CrossTargets G s y).card:ℤ) ≤ ((CrossTargets G s x).card:ℤ)
  · rw [max_eq_left h]
    have hh := shared_mark_budget hc hS hs hx hy hxy ex ey howners
    rw [pure_one_actual hc,pure_zero_actual] at hh
    simpa only [r35c_neighboursIn_card] using hh
  · rw [max_eq_right (le_of_not_ge h)]
    have hh := shared_mark_budget hc hS hs hy hx hxy.symm ey ex howners
    rw [pure_one_actual hc,pure_zero_actual] at hh
    simp only [r35c_neighboursIn_card] at hh
    linarith

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.pure_zero_actual
#print axioms Main7A2.AuditSpecial.MarkedBudget.pure_one_actual
#print axioms Main7A2.AuditSpecial.MarkedBudget.shared_mark_actual_budget
