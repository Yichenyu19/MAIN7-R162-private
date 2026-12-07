import Main7A2.R60CSaturatedOwnerSplit
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In the minimum-five independent region, the full incidences
are exactly the five-star total less the six incidences. -/
theorem r60c_independent_full_incidence (hc : SevenCritical G)
    (hmin : ∀ v, 5 ≤ G.degree v)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y) :
    edgesBetween G (degreeClass G 5) (degreeClass G 7) +
      edgesBetween G (degreeClass G 5) (degreeClass G 6) =
        5*((degreeClass G 5).card:ℤ) := by
  classical
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  change edgesBetween G A Q + edgesBetween G A W = _
  unfold edgesBetween
  rw [← sum_add_distrib]
  calc
    _ = ∑ _v ∈ A, (5:ℤ) := by
      apply sum_congr rfl
      intro v hv
      have hv5 := (mem_degreeClass G v 5).1 hv
      have hp := r68_five_six_full_partition hc hv5
        (fun w _ h => by have := hmin w; omega)
        (fun w e h => hind v w hv5 h e)
      rw [r35c_neighboursIn_card,r35c_neighboursIn_card,← r60c_fullNeighbours_eq_filter]
      have hW : W.filter (G.Adj v) =
          (G.neighborFinset v).filter (fun w => G.degree w = 6) := by
        ext w
        simp only [W,mem_filter,mem_degreeClass,SimpleGraph.mem_neighborFinset]
        tauto
      rw [hW]
      omega
    _ = _ := by simp [A,mul_comm]

/-- Four distinct small full supports consume at least eight
of the missing owner slots, independently of all other rows. -/
theorem r60c_small_support_deficit (hc : SevenCritical G)
    (hmin : ∀ v, 5 ≤ G.degree v)
    {S : Finset V} (hS : S ⊆ degreeClass G 7)
    (hsmall : ∀ v ∈ S, (lowHits G v).card ≤ 2) :
    edgesBetween G (degreeClass G 5) (degreeClass G 7) ≤
      4*((degreeClass G 7).card:ℤ) - 2*(S.card:ℤ) := by
  classical
  let A := degreeClass G 5
  let Q := degreeClass G 7
  have hpoint (q : V) (hq : q ∈ Q) :
      neighboursIn G A q ≤ 4 - (if q ∈ S then (2:ℤ) else 0) := by
    rw [r35c_neighboursIn_card,← r60c_lowHits_eq_five_filter hmin]
    by_cases hs : q ∈ S
    · have h := hsmall q hs
      simp [hs]
      omega
    · simp only [hs,if_false,sub_zero]
      by_cases hn : (lowHits G q).Nonempty
      · obtain ⟨v,hv⟩ := hn
        obtain ⟨e,hd⟩ := (mem_lowHits G q v).1 hv
        have h5 := hmin v
        have h := full_lowHits_bound G hc ((mem_degreeClass G q 7).1 hq) e
        omega
      · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
        norm_num
  have hh := sum_le_sum (s := Q) hpoint
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_filter] at hh
  have he : Q.filter (fun v => v ∈ S) = S := by
    ext v
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨hS h,h⟩⟩
  rw [he,sum_const,nsmul_eq_mul] at hh
  rw [edgesBetween_comm G (degreeClass G 5)]
  simpa [edgesBetween,A,Q,mul_comm] using hh

/-- The a=6,w=2 independent branch is impossible. Every step
is on actual vertices and edges, with no additional colour input. -/
theorem r60c_independent_six_two_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y)
    (ha : (degreeClass G 5).card = 6) (hw : (degreeClass G 6).card = 2)
    (hc0 : (ActualClean G).card = 0) : False := by
  classical
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  have heq : ((degreeClass G 6).card:ℤ) =
      8-((degreeClass G 5).card:ℤ)+((ActualClean G).card:ℤ) := by omega
  have hJ := (r59c_independent_six_equality hc hS hmin hind heq).2.1
  obtain ⟨q,hq,hsat⟩ := r59c_six_owners_saturation hc hS hmin hind ha (by omega)
  let O := A \ lowHits G q
  obtain ⟨hO,_,hall⟩ := r60c_saturated_owner_split hc hmin ha hq hsat hJ
  change O.card = 2 at hO
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < O.card by omega)
  obtain ⟨y,hy,hyn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x}:Finset V).card < O.card by simp [hO])
  have hxy : x ≠ y := fun h => hyn (by simp [h])
  have hx5 := (mem_degreeClass G x 5).1 (mem_sdiff.mp hx).1
  have hy5 := (mem_degreeClass G y 5).1 (mem_sdiff.mp hy).1
  change W.card = 2 at hw
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < W.card by omega)
  obtain ⟨t,ht,htn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({s}:Finset V).card < W.card by simp [hw])
  have hts : t ≠ s := fun h => htn (by simp [h])
  have hs6 := (mem_degreeClass G s 6).1 hs
  have ht6 := (mem_degreeClass G t 6).1 ht
  have ex := hall x hx s hs
  have ey := hall y hy s hs
  have ext := hall x hx t ht
  have eyt := hall y hy t ht
  have hd := r60c_two_six_disjoint_full hc hx5 hy5 hxy (hind x y hx5 hy5) hs6 ht6 hts ex ey ext
  let X := SmallFiveSupports G x
  let Y := SmallFiveSupports G y
  have hX : 2 ≤ X.card := r60c_two_six_small_supports hc hmin hx5
    (fun v e h => hind x v hx5 h e) hs6 ht6 hts ex ext hw
  have hY : 2 ≤ Y.card := r60c_two_six_small_supports hc hmin hy5
    (fun v e h => hind y v hy5 h e) hs6 ht6 hts ey eyt hw
  have hXY : Disjoint X Y := by
    apply disjoint_left.mpr
    intro v hv hv'
    exact disjoint_left.mp hd (mem_filter.mp hv).1 (mem_filter.mp hv').1
  have hcard : 4 ≤ (X ∪ Y).card := by rw [card_union_of_disjoint hXY]; omega
  have hsub : X ∪ Y ⊆ Q := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · exact (mem_degreeClass G v 7).2 ((mem_fullNeighbours G x v).1 (mem_filter.mp hv).1).2
    · exact (mem_degreeClass G v 7).2 ((mem_fullNeighbours G y v).1 (mem_filter.mp hv).1).2
  have hsmall (v : V) (hv : v ∈ X ∪ Y) : (lowHits G v).card ≤ 2 := by
    rcases mem_union.mp hv with hv | hv
    · exact (mem_filter.mp hv).2
    · exact (mem_filter.mp hv).2
  have hu := r60c_small_support_deficit hc hmin hsub hsmall
  have hlo := r60c_independent_full_incidence hc hmin hind
  have hq8 := (r51c_min_five_profile G hc hS hmin).1
  have hFive : FiveVertices G = A := by ext v; simp [FiveVertices,A]
  rw [hFive] at hq8
  change A.card = 6 at ha
  change Q.card = A.card + 2 at hq8
  change edgesBetween G A Q ≤ 4*(Q.card:ℤ)-2*((X∪Y).card:ℤ) at hu
  change edgesBetween G A Q + edgesBetween G A W = 5*(A.card:ℤ) at hlo
  change edgesBetween G A W = 2*(W.card:ℤ) at hJ
  omega

end Main7A2
#print axioms Main7A2.r60c_independent_full_incidence
#print axioms Main7A2.r60c_small_support_deficit
#print axioms Main7A2.r60c_independent_six_two_impossible
