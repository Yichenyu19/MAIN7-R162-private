import Main7A2.AuditR104StrongTerminal
import Main7A2.R49CFGeometryFinish
open Main7 Finset Main7.ProperEdgeColouring Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ResidualArms
open MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y h q w v z u : V} (P : ResidualArms G x y h q w v z u)
include P

theorem full_cover (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    degreeClass G 7 ⊆ fullNeighbours G y ∪ PrivateQuarticSupports G ∪ DoubleFull G := by
  classical
  obtain ⟨hZ,hN,hK,hD⟩ := P.equality_profile hc hS
  have h3 := P.no_cubic hc hS
  have hA := P.singleton_five hc hS
  have hsub : degreeClass G 7 ⊆ fullNeighbours G y ∪ PrivateQuarticSupports G ∪ DoubleFull G := by
    intro a ha
    have da := (mem_degreeClass G a 7).1 ha
    have hn : 0 < (lowHits G a).card := by
      by_contra h
      have hh : a ∈ ActualClean G := mem_filter.mpr ⟨mem_univ _,da,by omega⟩
      rw [hZ] at hh
      exact notMem_empty a hh
    by_cases hy : y ∈ lowHits G a
    · exact mem_union_left _ (mem_union_left _ ((mem_fullNeighbours G y a).2
        ⟨((mem_lowHits G a y).1 hy).1.symm,da⟩))
    have hall (b : V) (hb : b ∈ lowHits G a) : G.degree b = 4 := by
      have hd := ((mem_lowHits G a b).1 hb).2
      have hmin := r68_ordinary_min_degree hc hS b
      have hn3 : G.degree b ≠ 3 := by
        intro he
        have hm := (mem_degreeClass G b 3).2 he
        rw [h3] at hm
        exact notMem_empty b hm
      have hn5 : G.degree b ≠ 5 := by
        intro he
        have hm : b ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,he⟩
        rw [hA,mem_singleton] at hm
        exact hy (hm ▸ hb)
      omega
    by_cases h1 : (lowHits G a).card = 1
    · obtain ⟨b,hb⟩ := card_eq_one.mp h1
      have hm : b ∈ lowHits G a := by rw [hb]; simp
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,da,b,hall b hm,hb⟩))
    · have he : (Low G).filter (G.Adj a) = lowHits G a := by
        ext b
        constructor
        · intro hb
          obtain ⟨hb,e⟩ := mem_filter.mp hb
          have hd := (mem_filter.mp hb).2
          exact (mem_lowHits G a b).2 ⟨e,by omega⟩
        · intro hb
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [hall b hb]⟩,((mem_lowHits G a b).1 hb).1⟩
      exact mem_union_right _ (mem_filter.mpr ⟨ha,by rw [r35c_neighboursIn_card,he]; omega⟩)
  exact hsub

omit P in
theorem r105_edges_union_le (A B C : Finset V) :
    edgesBetween G (A ∪ B) C ≤ edgesBetween G A C + edgesBetween G B C := by
  rw [edgesBetween_comm G (A ∪ B) C,edgesBetween_comm G A C,edgesBetween_comm G B C]
  unfold edgesBetween
  rw [← sum_add_distrib]
  exact sum_le_sum (fun a _ => nb_union (G := G) A B a)

omit P in
theorem r105_full_six_cap (hc : SevenCritical G) {a b : V}
    (ha : G.degree a = 7) (e : G.Adj a b) (hb : G.degree b ≤ 5) :
    neighboursIn G (degreeClass G 6) a + (lowHits G a).card ≤ (G.degree b:ℤ)-1 := by
  have hf := full_count_val G hc e
  have h := four_class_degree hc a
  have hL := lowHits_split (G := G) a
  rw [ha] at h
  omega

theorem r105_six_incidence_cap (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    edgesBetween G (degreeClass G 7) (degreeClass G 6) ≤ 11 := by
  classical
  let F := degreeClass G 7
  let W := degreeClass G 6
  let A := fullNeighbours G y
  let N := PrivateQuarticSupports G
  let D := DoubleFull G
  obtain ⟨_,hN,_,hD⟩ := P.equality_profile hc hS
  have hcover : F ⊆ A ∪ N ∪ D := P.full_cover hc hS
  have h1 := r76_edgesBetween_mono_right (G := G) hcover W
  rw [edgesBetween_comm G W F,edgesBetween_comm G W (A ∪ N ∪ D)] at h1
  have h2 := r105_edges_union_le (G := G) (A ∪ N) D W
  have h3 := r105_edges_union_le (G := G) A N W
  have hq := r105_full_six_cap hc P.root.dq P.root.eq.symm (show G.degree y ≤ 5 by rw [P.root.dy])
  rw [P.third_private hc,card_singleton,P.root.dy] at hq
  obtain ⟨hw,hv⟩ := P.mixed_six_cap hc hS
  have hA : edgesBetween G A W ≤ 5 := by
    unfold edgesBetween
    change (∑ a ∈ fullNeighbours G y, neighboursIn G W a) ≤ 5
    rw [P.centre_full hc,sum_insert (by simp [P.hwq.symm,P.hvq.symm]),sum_pair P.hwv]
    change neighboursIn G W q + (neighboursIn G W w + neighboursIn G W v) ≤ 5
    change neighboursIn G W q + (1:ℤ) ≤ 4 at hq
    change neighboursIn G W w ≤ 1 at hw
    change neighboursIn G W v ≤ 1 at hv
    omega
  have hNrow (a : V) (ha : a ∈ N) : neighboursIn G W a ≤ 2 := by
    obtain ⟨_,da,b,db,hL⟩ := mem_filter.mp ha
    have hb : b ∈ lowHits G a := by rw [hL]; simp
    have h := r105_full_six_cap hc da ((mem_lowHits G a b).1 hb).1 (show G.degree b ≤ 5 by omega)
    rw [hL,card_singleton,db] at h
    change neighboursIn G W a + (1:ℤ) ≤ 3 at h
    omega
  have hN' := sum_le_sum (s := N) hNrow
  simp only [sum_const,nsmul_eq_mul] at hN'
  change edgesBetween G N W ≤ (N.card:ℤ)*2 at hN'
  change N.card = 2 at hN
  rw [hN] at hN'
  have hDrow (a : V) (ha : a ∈ D) : neighboursIn G W a ≤ 1 := by
    obtain ⟨hcard,_,_,hall⟩ := r97_double_exact hc hS ha
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (lowHits G a).card by omega)
    have db := hall b hb
    have da := (mem_degreeClass G a 7).1 (mem_filter.mp ha).1
    have h := r105_full_six_cap hc da ((mem_lowHits G a b).1 hb).1 (show G.degree b ≤ 5 by omega)
    rw [hcard,db] at h
    change neighboursIn G W a + (2:ℤ) ≤ 3 at h
    omega
  have hD' := sum_le_sum (s := D) hDrow
  simp only [sum_const,nsmul_eq_mul] at hD'
  change edgesBetween G D W ≤ (D.card:ℤ)*1 at hD'
  change D.card = 2 at hD
  rw [hD] at hD'
  change edgesBetween G F W ≤ 11
  omega

theorem r105_only_two_sixes (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    degreeClass G 6 = {x,h} := by
  classical
  let W := degreeClass G 6
  let F := degreeClass G 7
  let B : Finset V := {x,h}
  let O := W \ B
  have hB : B ⊆ W := by
    intro a ha
    simp only [B,mem_insert,mem_singleton] at ha
    rcases ha with he | he
    · rw [he]; exact (mem_degreeClass G x 6).2 P.root.dx
    · rw [he]; exact (mem_degreeClass G h 6).2 P.root.dh
  have hx := (P.six_degree_data hc hS (.inl rfl)).2.2.2
  have hh := (P.six_degree_data hc hS (.inr rfl)).2.2.2
  have hmarked : 8 ≤ edgesBetween G B F := by
    unfold edgesBetween
    dsimp [B]
    rw [sum_pair P.root.hx.symm]
    change 4 ≤ neighboursIn G F x at hx
    change 4 ≤ neighboursIn G F h at hh
    omega
  have hcap := P.r105_six_incidence_cap hc hS
  rw [edgesBetween_comm G F W] at hcap
  have he := r76_edgesBetween_sdiff_add (G := G) hB F
  change edgesBetween G O F + edgesBetween G B F = edgesBetween G W F at he
  have hout : edgesBetween G O F ≤ 3 := by omega
  have hrow (a : V) (ha : a ∈ O) : 2 ≤ neighboursIn G F a := by
    have da := (mem_degreeClass G a 6).1 (mem_sdiff.mp ha).1
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (G.neighborFinset a).card by
      rw [SimpleGraph.card_neighborFinset_eq_degree,da]; omega)
    exact full_count_two G hc ((G.mem_neighborFinset a b).1 hb)
  have hsum := sum_le_sum (s := O) hrow
  simp only [sum_const,nsmul_eq_mul] at hsum
  change (O.card:ℤ)*2 ≤ edgesBetween G O F at hsum
  have hO : O.card ≤ 1 := by omega
  by_contra hn
  have hnon : O.Nonempty := by
    apply card_pos.mp
    by_contra hz
    have heq : O = ∅ := card_eq_zero.mp (by omega)
    have hWB : W ⊆ B := by
      intro a ha
      by_contra hn'
      have hm : a ∈ O := mem_sdiff.mpr ⟨ha,hn'⟩
      rw [heq] at hm
      exact notMem_empty a hm
    exact hn (Subset.antisymm hWB hB)
  obtain ⟨a,ha⟩ := hnon
  have haW := (mem_sdiff.mp ha).1
  have haB := (mem_sdiff.mp ha).2
  have da := (mem_degreeClass G a 6).1 haW
  have hax : a ≠ x := fun he => haB (by simp [B,he])
  have hah : a ≠ h := fun he => haB (by simp [B,he])
  have haF : neighboursIn G F a ≤ 3 := by
    have h := single_le_sum (f := fun b => neighboursIn G F b)
      (fun b _ => by rw [r35c_neighboursIn_card]; positivity) ha
    change neighboursIn G F a ≤ edgesBetween G O F at h
    omega
  have ha6 : neighboursIn G W a = 0 := by
    rw [r35c_neighboursIn_card]
    have hzero : W.filter (G.Adj a) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨hb,eb⟩ := mem_filter.mp hb
      have db := (mem_degreeClass G b 6).1 hb
      by_cases hbx : b = x
      · subst b
        rcases P.six_neighbour_restriction hc hS (.inl rfl) eb.symm with hh | hh | hh | hh
        · rw [hh,P.root.dy] at da; omega
        · exact hax hh
        · exact hah hh
        · omega
      by_cases hbh : b = h
      · subst b
        rcases P.six_neighbour_restriction hc hS (.inr rfl) eb.symm with hh | hh | hh | hh
        · rw [hh,P.root.dy] at da; omega
        · exact hax hh
        · exact hah hh
        · omega
      have hbO : b ∈ O := mem_sdiff.mpr ⟨hb,by simp [B,hbx,hbh]⟩
      exact eb.ne (card_le_one.mp hO a ha b hbO)
    simp [hzero]
  have ha5 : neighboursIn G (FiveVertices G) a = 0 := by
    rw [P.singleton_five hc hS,r35c_neighboursIn_card]
    have he : ¬ G.Adj a y := by
      intro e
      have hm : a ∈ (G.neighborFinset y).erase x := mem_erase.mpr ⟨hax,(G.mem_neighborFinset y a).2 e.symm⟩
      rw [P.physical_stems] at hm
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with hh | hh | hh | hh
      · exact hah hh
      · rw [hh,P.root.dq] at da; omega
      · rw [hh,(P.root.arms w P.ew P.hwx P.hwh P.hwq).1] at da; omega
      · rw [hh,(P.root.arms v P.ev P.hvx P.hvh P.hvq).1] at da; omega
    simp [he]
  have haL : neighboursIn G (Low G) a = 0 := by
    rw [r35c_neighboursIn_card]
    have hzero : (Low G).filter (G.Adj a) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨hb,eb⟩ := mem_filter.mp hb
      have db := (mem_filter.mp hb).2
      have hmin := r68_ordinary_min_degree hc hS b
      have hn3 : G.degree b ≠ 3 := by
        intro he
        have hm := (mem_degreeClass G b 3).2 he
        rw [P.no_cubic hc hS] at hm
        exact notMem_empty b hm
      have hf := r51c_quartic_all_full G hc hS (show G.degree b = 4 by omega) a eb.symm
      omega
    simp [hzero]
  have htot := four_class_degree hc a
  rw [haL,ha5,ha6,da] at htot
  change 0 + 0 + 0 + neighboursIn G F a = (6:ℤ) at htot
  omega

end Main7A2.AuditSpecial.ResidualArms
#print axioms Main7A2.AuditSpecial.ResidualArms.full_cover
#print axioms Main7A2.AuditSpecial.ResidualArms.r105_six_incidence_cap
#print axioms Main7A2.AuditSpecial.ResidualArms.r105_only_two_sixes
