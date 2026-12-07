import Main7A2.AuditR98HalfSigmaProfile
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- With a unique five-owner, every pure owned support is private. -/
theorem r98_single_pure_private (hc : SevenCritical G)
    {x : V} (hx : FiveVertices G = {x}) (hx5 : G.degree x = 5) :
    PureOwned G = ActualFiveReceivers G := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨hwP,hF⟩ := mem_filter.mp hw
    obtain ⟨hw7,hL⟩ := mem_filter.mp hwP
    have hd := (mem_degreeClass G w 7).1 hw7
    rw [r35c_neighboursIn_card,hx] at hF
    have h1 : (({x}:Finset V).filter (G.Adj w)).card = 1 := by
      have h := card_filter_le ({x}:Finset V) (G.Adj w)
      rw [card_singleton] at h
      omega
    have hF1 : neighboursIn G (FiveVertices G) w = 1 := by
      rw [r35c_neighboursIn_card,hx,h1]
      norm_num
    have hsplit := lowHits_split (G := G) w
    have hcard : (lowHits G w).card = 1 := by omega
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (({x}:Finset V).filter (G.Adj w)).card by omega)
    have he : u = x := mem_singleton.mp (mem_filter.mp hu).1
    have ex : G.Adj w x := he ▸ (mem_filter.mp hu).2
    exact (five_receiver_iff_one_on_edge hc hx5 ((mem_fullNeighbours G x w).2 ⟨ex.symm,hd⟩)).2 hcard
  · intro hw
    obtain ⟨_,hw7,y,hy,hL⟩ := mem_filter.mp hw
    have hyA : y ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,hy⟩
    rw [hx,mem_singleton] at hyA
    subst y
    have ex : G.Adj w x := ((mem_lowHits G w x).1 (by rw [hL]; simp)).1
    have hF : neighboursIn G (FiveVertices G) w = 1 := by
      rw [r35c_neighboursIn_card,hx]
      rw [filter_singleton,if_pos ex,card_singleton]
      norm_num
    have hs := lowHits_split (G := G) w
    rw [hL,card_singleton,hF] at hs
    have hL0 : neighboursIn G (Low G) w = 0 := by omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_degreeClass G w 7).2 hw7,hL0⟩,by omega⟩

theorem r98_single_private_eq (hx : FiveVertices G = {x}) :
    PNeighbours G x = ActualFiveReceivers G := by
  classical
  ext w
  constructor
  · exact fun h => (mem_filter.mp h).1
  · intro h
    obtain ⟨_,_,v,hv,hL⟩ := mem_filter.mp h
    have hA : v ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,hv⟩
    rw [hx,mem_singleton] at hA
    have ev : G.Adj w v := ((mem_lowHits G w v).1 (by rw [hL]; simp)).1
    exact mem_filter.mpr ⟨h,by simpa [hA] using ev.symm⟩

/-- The half-budget's remaining graph-level population is unique:
three mixed supports, one clean, one private-four support and
one or two quartics. No new colour-table premise is used. -/
theorem r98_half_sigma_population (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hσ : (∑ v ∈ FiveVertices G, clmzCharge G v) = 1/2) :
    ∃ x, FiveVertices G = {x} ∧ fullNeighbours G x = MixedOwned G ∧
      (MixedOwned G).card = 3 ∧ ActualFiveReceivers G = ∅ ∧
      PureOwned G = ∅ ∧ (ActualClean G).card = 1 ∧
      (PrivateQuarticSupports G).card = 1 ∧
      ((degreeClass G 4).card = 1 ∨ (degreeClass G 4).card = 2) := by
  classical
  obtain ⟨x,hx,hx5,hf,hp,hs⟩ := r98_half_sigma_single hc hS hσ
  have hP : ActualFiveReceivers G = ∅ := by
    rwa [r98_single_private_eq hx] at hp
  have hU := r98_single_pure_private hc hx hx5
  rw [hP] at hU
  have hF : fullNeighbours G x = MixedOwned G := by
    ext w
    constructor
    · intro hw
      obtain ⟨e,hw7⟩ := (mem_fullNeighbours G x w).1 hw
      have hJ : neighboursIn G (FiveVertices G) w = 1 := by
        rw [r35c_neighboursIn_card,hx]
        rw [filter_singleton,if_pos e.symm,card_singleton]
        norm_num
      have hL : 0 ≤ neighboursIn G (Low G) w := by rw [r35c_neighboursIn_card]; positivity
      have hLp : 0 < neighboursIn G (Low G) w := by
        by_contra hn
        have hm : w ∈ PureOwned G := mem_filter.mpr ⟨mem_filter.mpr
          ⟨(mem_degreeClass G w 7).2 hw7,by omega⟩,by omega⟩
        rw [hU] at hm
        simp at hm
      exact mem_filter.mpr ⟨(mem_degreeClass G w 7).2 hw7,by omega,hLp⟩
    · intro hw
      obtain ⟨hw7,hj,_⟩ := mem_filter.mp hw
      rw [r35c_neighboursIn_card,hx] at hj
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (({x}:Finset V).filter (G.Adj w)).card by omega)
      have he := mem_singleton.mp (mem_filter.mp hy).1
      exact (mem_fullNeighbours G x w).2 ⟨he ▸ (mem_filter.mp hy).2.symm,(mem_degreeClass G w 7).1 hw7⟩
  have hb3 : (MixedOwned G).card = 3 := by rwa [hF] at hf
  have hA1 : (FiveVertices G).card = 1 := by rw [hx,card_singleton]
  have he0 : edgesBetween G (FiveVertices G) (FiveVertices G) = 0 := by
    rw [hx]
    unfold edgesBetween
    simp [r35c_neighboursIn_card]
  have hB := r97_exact_marked_budget hc hS
  rw [hσ,hA1,hb3,he0] at hB
  norm_num at hB
  have hBn : (0:ℚ) ≤ (Budget G:ℚ) := by exact_mod_cast r95_budget_nonneg hc
  have hzpos : (0:ℚ) < (ActualClean G).card := by linarith
  have hzle := r43c_ordinary_five_clean_le_one G hc hS hx5
  have hz : (ActualClean G).card = 1 := by
    have h : 0 < (ActualClean G).card := by exact_mod_cast hzpos
    omega
  have hN := r97_exact_ordinary_budget hc hS
  rw [hσ,hz] at hN
  norm_num at hN
  have hN1 : (PrivateQuarticSupports G).card = 1 := by
    have h : ((PrivateQuarticSupports G).card:ℚ) = 1 := by linarith
    exact_mod_cast h
  have hk := (r97_quartic_boundary_even hc hS).2.1
  rw [hN1,hb3] at hk
  have hI := r97_quartic_incidence hc hS
  rw [hN1,hb3] at hI
  norm_num at hI
  exact ⟨x,hx,hF,hb3,hP,hU,hz,hN1,by omega⟩

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r98_single_pure_private
#print axioms Main7A2.AuditSpecial.MarkedBudget.r98_single_private_eq
#print axioms Main7A2.AuditSpecial.MarkedBudget.r98_half_sigma_population
