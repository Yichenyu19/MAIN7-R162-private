import Main7A2.AuditR97QuarticSupportExact
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The ordinary payment rule on every actual ordered vertex pair. -/
theorem r97_ordinary_send_exact (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (v w : V) :
    clmzSend G v w = if G.degree v = 7 ∧ w ∈ lowHits G v then
      1 / ((lowHits G v).card:ℚ) else 0 := by
  classical
  obtain ⟨hA,hB,hC,hmin,_⟩ := r43c_ordinary_gateway G hc hS
  by_cases e : G.Adj v w
  · have hw2 : G.degree w ≠ 2 := by have := hmin w; omega
    have hn64 : ¬ (G.degree v = 5 ∧ G.degree w = 4) := by
      rintro ⟨hv,hw⟩
      exact r44c_no_tight45 G hc hS hw hv e.symm
    have hn63 : ¬ (G.degree v = 6 ∧ G.degree w = 3) := by
      rintro ⟨hv,hw⟩
      have hh := r68_cubic_neighbours_full hc hS hw e.symm
      omega
    by_cases hv : G.degree v = 7
    · by_cases hw : w ∈ lowHits G v
      · have hw5 := ((mem_lowHits G v w).1 hw).2
        have hp := card_pos.mpr ⟨w,hw⟩
        have hne : (lowHits G v).card ≠ 0 := by omega
        by_cases h3 : G.degree w = 3
        · have he := r68_cubic_neighbour_private hc hS h3 e.symm
          norm_num [clmzSend,e,hv,h3,he,hw,hA,hB,hC]
        · have h45 : G.degree w = 4 ∨ G.degree w = 5 := by have := hmin w; omega
          rcases h45 with h | h <;> simp [clmzSend,e,hv,h,hw,hne,hA,hB,hC]
      · have hgt : 5 < G.degree w := by
          by_contra h
          exact hw ((mem_lowHits G v w).2 ⟨e,by omega⟩)
        have h3 : G.degree w ≠ 3 := by omega
        have h4 : G.degree w ≠ 4 := by omega
        have h5 : G.degree w ≠ 5 := by omega
        by_cases h0 : (lowHits G v).card = 0 <;>
          simp [clmzSend,e,hv,hw,h0,hw2,h3,h4,h5,hA,hB,hC]
    · simp [clmzSend,e,hv,hn64,hn63,hC]
  · have hn : w ∉ lowHits G v := fun h => e ((mem_lowHits G v w).1 h).1
    simp [clmzSend,e,hn]

theorem r97_high_charge_exact (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {v : V} (hv : 6 ≤ G.degree v) :
    clmzCharge G v = if v ∈ ActualClean G then 1 else 0 := by
  classical
  have hrecv : (∑ w, clmzSend G w v) = 0 := by
    apply sum_eq_zero
    intro w _
    have hn : v ∉ lowHits G w := fun h => by
      have hh := ((mem_lowHits G w v).1 h).2
      omega
    simp [r97_ordinary_send_exact hc hS w v,hn]
  have hmax := hc.max_degree_le v
  have hcase : G.degree v = 6 ∨ G.degree v = 7 := by omega
  rcases hcase with h6 | h7
  · have hs : (∑ w, clmzSend G v w) = 0 := by
      apply sum_eq_zero
      intro w _
      simp [r97_ordinary_send_exact hc hS v w,h6]
    have hnc : v ∉ ActualClean G := fun h => by have hh := (mem_filter.mp h).2.1; omega
    simp [clmzCharge,h6,hs,hrecv,hnc]
  · by_cases h0 : (lowHits G v).card = 0
    · have hC : v ∈ ActualClean G := mem_filter.mpr ⟨mem_univ _,h7,h0⟩
      have he : lowHits G v = ∅ := card_eq_zero.mp h0
      have hs : (∑ w, clmzSend G v w) = 0 := by
        apply sum_eq_zero
        intro w _
        simp [r97_ordinary_send_exact hc hS v w,h7,he]
      norm_num [clmzCharge,h7,hs,hrecv,hC]
    · have hnc : v ∉ ActualClean G := fun h => h0 (mem_filter.mp h).2.2
      have hs : (∑ w, clmzSend G v w) = 1 := by
        simp_rw [r97_ordinary_send_exact hc hS v,h7,true_and]
        rw [← sum_filter]
        have he : univ.filter (fun w => w ∈ lowHits G v) = lowHits G v := by ext w; simp
        rw [he,sum_const,nsmul_eq_mul]
        have hn : ((lowHits G v).card:ℚ) ≠ 0 := by exact_mod_cast h0
        field_simp
      norm_num [clmzCharge,h7,hs,hrecv,hnc]

/-- No ordinary charge is lost: the paper's sigma+z+N/2=2
is an equality of physical finite sums. -/
theorem r97_exact_ordinary_budget (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    (∑ v ∈ FiveVertices G, clmzCharge G v) + ((ActualClean G).card:ℚ) +
      ((PrivateQuarticSupports G).card:ℚ)/2 = 2 := by
  classical
  have hpoint (v : V) :
      clmzCharge G v = (if v ∈ degreeClass G 4 then clmzCharge G v else 0) +
        (if v ∈ FiveVertices G then clmzCharge G v else 0) +
        (if v ∈ ActualClean G then 1 else 0) := by
    have hlo := r68_ordinary_min_degree hc hS v
    by_cases h3 : G.degree v = 3
    · rw [clmzCharge_three_zero G hc h3]
      simp [mem_degreeClass,FiveVertices,ActualClean,h3]
    · by_cases h4 : G.degree v = 4
      · simp [mem_degreeClass,FiveVertices,ActualClean,h4]
      · by_cases h5 : G.degree v = 5
        · simp [mem_degreeClass,FiveVertices,ActualClean,h5]
        · have h6 : 6 ≤ G.degree v := by omega
          have hh := r97_high_charge_exact hc hS h6
          simpa [mem_degreeClass,FiveVertices,h4,h5] using hh
  have hs := sum_congr (s₁ := (univ:Finset V)) rfl (fun v _ => hpoint v)
  simp only [sum_add_distrib] at hs
  rw [← sum_filter,← sum_filter,← sum_filter] at hs
  have hA : univ.filter (fun v => v ∈ degreeClass G 4) = degreeClass G 4 := by ext v; simp
  have hF : univ.filter (fun v => v ∈ FiveVertices G) = FiveVertices G := by ext v; simp
  have hZ : univ.filter (fun v => v ∈ ActualClean G) = ActualClean G := by ext v; simp
  rw [hA,hF,hZ,sum_const,nsmul_eq_mul,mul_one,r97_quartic_charge_sum hc hS] at hs
  have ht := clmzCharge_total G
  have hd := r51c_excess_two G hc hS
  have he := defectSum_eq G
  unfold edgeCount vertexCount at he
  have hT : (2:ℚ) * G.edgeFinset.card - 6 * Fintype.card V = 2 := by
    exact_mod_cast (show 2*(G.edgeFinset.card:ℤ)-6*(Fintype.card V:ℤ)=2 by omega)
  rw [hT] at ht
  linarith

/-- The slack parameter is now the manuscript's integer capacity
expressed in terms of actual mixed supports, without any Q3 exception. -/
theorem r97_exact_marked_budget (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    (Budget G:ℚ) =
      4*(∑ x ∈ FiveVertices G, clmzCharge G x) +
      (edgesBetween G (FiveVertices G) (FiveVertices G):ℚ) +
      5*((ActualClean G).card:ℚ) - ((FiveVertices G).card:ℚ) -
      ((MixedOwned G).card:ℚ) := by
  classical
  have hpoint (v : V) (hv : v ∈ MixedOwned G) : MixedCost G v = 1 :=
    (r97_mixed_exact hc hS hv).2.2.2
  have hb := budget_charge_identity hc hS (fun x y hx hy e => r44c_no_tight45 G hc hS hy hx e.symm)
  rw [sum_congr rfl hpoint] at hb
  simpa [nsmul_eq_mul] using hb

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r97_ordinary_send_exact
#print axioms Main7A2.AuditSpecial.MarkedBudget.r97_high_charge_exact
#print axioms Main7A2.AuditSpecial.MarkedBudget.r97_exact_ordinary_budget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r97_exact_marked_budget
