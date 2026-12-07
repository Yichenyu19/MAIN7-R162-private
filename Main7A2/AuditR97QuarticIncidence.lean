import Main7A2.AuditR97QuarticSupportExact
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Exact physical incidence partition of a full vertex's quartic legs. -/
theorem r97_quartic_row_identity (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {w : V} (hw : G.degree w = 7) :
    neighboursIn G (degreeClass G 4) w =
      (if w ∈ PrivateQuarticSupports G then (1:ℤ) else 0) +
      (if w ∈ MixedOwned G then 1 else 0) +
      (if w ∈ DoubleFull G then 2 else 0) := by
  classical
  have h7 : w ∈ degreeClass G 7 := (mem_degreeClass G w 7).2 hw
  have hF : 0 ≤ neighboursIn G (FiveVertices G) w := by rw [r35c_neighboursIn_card]; positivity
  have hL : 0 ≤ neighboursIn G (Low G) w := by rw [r35c_neighboursIn_card]; positivity
  have hsplit := lowHits_split (G := G) w
  by_cases h3 : ∃ p, G.Adj w p ∧ G.degree p = 3
  · obtain ⟨p,ep,hp⟩ := h3
    have he := r68_cubic_neighbour_private hc hS hp ep.symm
    have hL1 : (lowHits G w).card = 1 := by rw [he,card_singleton]
    have hQ0 : (degreeClass G 4).filter (G.Adj w) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hv4 := (mem_degreeClass G v 4).1 (mem_filter.mp hv).1
      have hm := (mem_lowHits G w v).2 ⟨(mem_filter.mp hv).2,by omega⟩
      rw [he,mem_singleton] at hm
      rw [hm,hp] at hv4
      omega
    have hnQ : w ∉ PrivateQuarticSupports G := by
      intro hm
      have hh := r97_private_four_unique w hm
      rw [r35c_neighboursIn_card,hQ0,card_empty] at hh
      norm_num at hh
    have hnM : w ∉ MixedOwned G := fun h => by
      have hh := (r97_mixed_exact hc hS h).1
      omega
    have hnD : w ∉ DoubleFull G := fun h => by
      have hh := (r97_double_exact hc hS h).1
      omega
    simp [r35c_neighboursIn_card,hQ0,hnQ,hnM,hnD]
  · have he : (degreeClass G 4).filter (G.Adj w) = (Low G).filter (G.Adj w) := by
      ext p
      simp only [mem_filter,mem_degreeClass,Low,mem_univ,true_and]
      constructor
      · rintro ⟨hp,e⟩
        exact ⟨by omega,e⟩
      · rintro ⟨hp,e⟩
        have hmin := r68_ordinary_min_degree hc hS p
        have hn : G.degree p ≠ 3 := fun h => h3 ⟨p,e,h⟩
        exact ⟨by omega,e⟩
    have hq : neighboursIn G (degreeClass G 4) w = neighboursIn G (Low G) w := by
      simp only [r35c_neighboursIn_card,he]
    by_cases hL0 : neighboursIn G (Low G) w = 0
    · have hnQ : w ∉ PrivateQuarticSupports G := by
        intro h
        have hh := r97_private_four_unique w h
        omega
      have hnM : w ∉ MixedOwned G := fun h => by have hh := (mem_filter.mp h).2.2; omega
      have hnD : w ∉ DoubleFull G := fun h => by have hh := (mem_filter.mp h).2; omega
      simp [hq,hL0,hnQ,hnM,hnD]
    · have hp : 0 < ((degreeClass G 4).filter (G.Adj w)).card := by
        have hh : 0 < neighboursIn G (degreeClass G 4) w := by omega
        rw [r35c_neighboursIn_card] at hh
        omega
      obtain ⟨p,hp⟩ := card_pos.mp hp
      have hp4 := (mem_degreeClass G p 4).1 (mem_filter.mp hp).1
      have ep := (mem_filter.mp hp).2
      have hcap := r95_quartic_Q3_closed hc hS hp4 ((mem_fullNeighbours G p w).2 ⟨ep.symm,hw⟩)
      have hcases : (neighboursIn G (Low G) w = 1 ∧ neighboursIn G (FiveVertices G) w = 0) ∨
          (neighboursIn G (Low G) w = 1 ∧ neighboursIn G (FiveVertices G) w = 1) ∨
          (neighboursIn G (Low G) w = 2 ∧ neighboursIn G (FiveVertices G) w = 0) := by omega
      rcases hcases with ⟨h1,h0⟩ | ⟨h1,hf⟩ | ⟨h2,h0⟩
      · have hcard : (lowHits G w).card = 1 := by omega
        have hmem : p ∈ lowHits G w := (mem_lowHits G w p).2 ⟨ep,by omega⟩
        have hs : lowHits G w = {p} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem) (by rw [hcard,card_singleton])).symm
        have hQ : w ∈ PrivateQuarticSupports G := mem_filter.mpr ⟨mem_univ _,hw,p,hp4,hs⟩
        have hnM : w ∉ MixedOwned G := fun h => by have hh := (mem_filter.mp h).2.1; omega
        have hnD : w ∉ DoubleFull G := fun h => by have hh := (mem_filter.mp h).2; omega
        simp [hq,h1,hQ,hnM,hnD]
      · have hM : w ∈ MixedOwned G := mem_filter.mpr ⟨h7,by omega,by omega⟩
        have hnQ : w ∉ PrivateQuarticSupports G := by
          intro h
          obtain ⟨_,_,p,_,hp⟩ := mem_filter.mp h
          rw [hp,card_singleton] at hsplit
          omega
        have hnD : w ∉ DoubleFull G := fun h => by have hh := (mem_filter.mp h).2; omega
        simp [hq,h1,hM,hnQ,hnD]
      · have hD : w ∈ DoubleFull G := mem_filter.mpr ⟨h7,by omega⟩
        have hnQ : w ∉ PrivateQuarticSupports G := by
          intro h
          obtain ⟨_,_,p,_,hp⟩ := mem_filter.mp h
          rw [hp,card_singleton] at hsplit
          omega
        have hnM : w ∉ MixedOwned G := fun h => by have hh := (mem_filter.mp h).2.1; omega
        simp [hq,h2,hD,hnQ,hnM]

/-- The manuscript's identity 4k = N+b+2t on actual graph sets. -/
theorem r97_quartic_incidence (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    4*((degreeClass G 4).card:ℤ) =
      ((PrivateQuarticSupports G).card:ℤ) + ((MixedOwned G).card:ℤ) +
        2*((DoubleFull G).card:ℤ) := by
  classical
  let A := degreeClass G 4
  let F := degreeClass G 7
  let N := PrivateQuarticSupports G
  let B := MixedOwned G
  let T := DoubleFull G
  have hf (v : V) (hv : v ∈ A) : neighboursIn G F v = 4 := by
    have hd := (mem_degreeClass G v 4).1 hv
    have he : F.filter (G.Adj v) = fullNeighbours G v := by
      ext w
      simp [F,mem_degreeClass,mem_fullNeighbours,and_comm]
    rw [r35c_neighboursIn_card,he,r94_quartic_full_card hc hS hd]
    norm_num
  have hA : edgesBetween G A F = 4*(A.card:ℤ) := by
    unfold edgesBetween
    rw [sum_congr rfl hf]
    simp [mul_comm]
  have hrow (v : V) (hv : v ∈ F) :
      neighboursIn G A v = (if v ∈ N then (1:ℤ) else 0) +
        (if v ∈ B then 1 else 0) + (if v ∈ T then 2 else 0) :=
    r97_quartic_row_identity hc hS ((mem_degreeClass G v 7).1 hv)
  have hN : F.filter (fun v => v ∈ N) = N := by
    ext v
    simp only [mem_filter]
    exact ⟨And.right,fun hv => ⟨(mem_degreeClass G v 7).2 (mem_filter.mp hv).2.1,hv⟩⟩
  have hB : F.filter (fun v => v ∈ B) = B := by
    ext v
    simp only [mem_filter]
    exact ⟨And.right,fun hv => ⟨(mem_filter.mp hv).1,hv⟩⟩
  have hT : F.filter (fun v => v ∈ T) = T := by
    ext v
    simp only [mem_filter]
    exact ⟨And.right,fun hv => ⟨(mem_filter.mp hv).1,hv⟩⟩
  have hi : edgesBetween G F A = (N.card:ℤ) + B.card + 2*(T.card:ℤ) := by
    unfold edgesBetween
    rw [sum_congr rfl hrow,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
      hN,hB,hT]
    simp [nsmul_eq_mul,mul_comm]
  have hh := edgesBetween_comm G A F
  change 4*(A.card:ℤ) = (N.card:ℤ) + B.card + 2*(T.card:ℤ)
  omega

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r97_quartic_row_identity
#print axioms Main7A2.AuditSpecial.MarkedBudget.r97_quartic_incidence
