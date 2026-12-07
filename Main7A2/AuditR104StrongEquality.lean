import Main7A2.AuditR104StrongSixCapacity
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

theorem singleton_five (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    FiveVertices G = {y} := by
  classical
  have hcap := P.global_capacity hc hS
  have hcapQ : (8:ℚ) ≤ 4 + 4*(ActualClean G).card + 2*(PrivateQuarticSupports G).card := by
    exact_mod_cast hcap
  have hb := r97_exact_ordinary_budget hc hS
  have hs := r99_sigma_ge_one hc hS
  have hsig : (∑ a ∈ FiveVertices G, clmzCharge G a) = 1 := by linarith
  have hy : y ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,P.root.dy⟩
  apply Subset.antisymm ?_ (singleton_subset_iff.mpr hy)
  intro a ha
  by_contra hn
  have hay : a ≠ y := fun he => hn (mem_singleton.mpr he)
  have hq := r94_five_quarter hc hS (mem_filter.mp ha).2
  have hsub : ({y,a}:Finset V) ⊆ FiveVertices G := by
    intro b hb
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with he | he
    · rw [he]; exact hy
    · rw [he]; exact ha
  have hsum := sum_le_sum_of_subset_of_nonneg (f := clmzCharge G) hsub
    (fun b _ _ => (r43c_ordinary_gateway G hc hS).2.2.2.2 b)
  rw [sum_pair hay.symm,P.centre_charge hc hS,hsig] at hsum
  linarith

theorem mixed_pair (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    MixedOwned G = {w,v} := by
  classical
  have hA := P.singleton_five hc hS
  obtain ⟨hz,hu,_⟩ := P.quartic_ends hc
  have hq := P.third_private hc
  ext b
  constructor
  · intro hb
    have hm := (mem_filter.mp hb)
    have hpos := hm.2.1
    rw [r35c_neighboursIn_card,hA] at hpos
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (({y}:Finset V).filter (G.Adj b)).card by omega)
    have hay := mem_singleton.mp (mem_filter.mp ha).1
    have hbF : b ∈ fullNeighbours G y :=
      (mem_fullNeighbours G y b).2 ⟨hay ▸ (mem_filter.mp ha).2.symm,(mem_degreeClass G b 7).1 hm.1⟩
    rw [P.centre_full hc] at hbF
    simp only [mem_insert,mem_singleton] at hbF ⊢
    rcases hbF with he | he | he
    · subst b
      have hh := (r97_mixed_exact hc hS hb).1
      rw [hq,card_singleton] at hh
      omega
    · exact .inl he
    · exact .inr he
  · intro hb
    have data {a t : V} (da : G.degree a = 7) (e : G.Adj y a) (f : G.Adj a t)
        (dt : G.degree t = 4) : a ∈ MixedOwned G := by
      refine mem_filter.mpr ⟨(mem_degreeClass G a 7).2 da,?_,?_⟩
      · rw [r35c_neighboursIn_card]
        have hp := card_pos.mpr (show ((FiveVertices G).filter (G.Adj a)).Nonempty from
          ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,P.root.dy⟩,e.symm⟩⟩)
        omega
      · rw [r35c_neighboursIn_card]
        have hp := card_pos.mpr (show ((Low G).filter (G.Adj a)).Nonempty from
          ⟨t,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,f⟩⟩)
        omega
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with he | he
    · subst b; exact data (P.root.arms w P.ew P.hwx P.hwh P.hwq).1 P.ew P.ez hz
    · subst b; exact data (P.root.arms v P.ev P.hvx P.hvh P.hvq).1 P.ev P.eu hu

/-- The equality profile follows from the global quartic boundary
inequality; no separate private support choice is needed. -/
theorem equality_profile (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    ActualClean G = ∅ ∧ (PrivateQuarticSupports G).card = 2 ∧
      degreeClass G 4 = {z,u} ∧ (DoubleFull G).card = 2 := by
  classical
  obtain ⟨hz,hu,hzu⟩ := P.quartic_ends hc
  have hsub : ({z,u}:Finset V) ⊆ degreeClass G 4 := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with he | he
    · rw [he]; exact (mem_degreeClass G z 4).2 hz
    · rw [he]; exact (mem_degreeClass G u 4).2 hu
  have hk := card_le_card hsub
  rw [card_pair hzu] at hk
  have hb := r97_exact_ordinary_budget hc hS
  rw [P.singleton_five hc hS,sum_singleton,P.centre_charge hc hS] at hb
  have hm : (MixedOwned G).card = 2 := by rw [P.mixed_pair hc hS,card_pair P.hwv]
  have hbound := (r97_quartic_boundary_even hc hS).2.1
  rw [hm] at hbound
  have hznon : (0:ℚ) ≤ (ActualClean G).card := by positivity
  have hN : (PrivateQuarticSupports G).card = 2 := by
    have hNlo : (2:ℚ) ≤ (PrivateQuarticSupports G).card := by
      exact_mod_cast (show 2 ≤ (PrivateQuarticSupports G).card by omega)
    have hNhi : ((PrivateQuarticSupports G).card:ℚ) ≤ 2 := by linarith
    exact_mod_cast (le_antisymm hNhi hNlo)
  have hz0 : ActualClean G = ∅ := by
    rw [hN] at hb
    have hzero : ((ActualClean G).card:ℚ) = 0 := by norm_num at hb; linarith
    exact card_eq_zero.mp (by exact_mod_cast hzero)
  have hk2 : (degreeClass G 4).card = 2 := by omega
  have hK : degreeClass G 4 = {z,u} :=
    (eq_of_subset_of_card_le hsub (by rw [hk2,card_pair hzu])).symm
  have hD := r97_quartic_incidence hc hS
  rw [hk2,hN,hm] at hD
  exact ⟨hz0,hN,hK,by omega⟩

theorem receiver_singleton (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    ActualFiveReceivers G = {q} := by
  classical
  have hA := P.singleton_five hc hS
  have hq := P.third_private hc
  obtain ⟨hw,hv⟩ := P.arms_hits hc hS
  ext a
  constructor
  · intro ha
    obtain ⟨_,da,b,db,hL⟩ := mem_filter.mp ha
    have hb : b ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,db⟩
    rw [hA,mem_singleton] at hb
    have hm : b ∈ lowHits G a := by rw [hL]; simp
    have e := (mem_lowHits G a b).1 hm
    have haF : a ∈ fullNeighbours G y := (mem_fullNeighbours G y a).2 ⟨hb ▸ e.1.symm,da⟩
    rw [P.centre_full hc] at haF
    simp only [mem_insert,mem_singleton] at haF ⊢
    rcases haF with he | he | he
    · exact he
    · subst a
      have hh := congrArg Finset.card (hw.symm.trans hL)
      rw [card_pair P.hzy,card_singleton] at hh
      omega
    · subst a
      have hh := congrArg Finset.card (hv.symm.trans hL)
      rw [card_pair P.huy,card_singleton] at hh
      omega
  · intro ha
    have he := mem_singleton.mp ha
    subst a
    exact mem_filter.mpr ⟨mem_univ _,P.root.dq,y,P.root.dy,hq⟩

theorem no_cubic (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    degreeClass G 3 = ∅ := by
  classical
  obtain ⟨hZ,_,_,_⟩ := P.equality_profile hc hS
  have hR := P.receiver_singleton hc hS
  apply eq_empty_iff_forall_notMem.mpr
  intro b hb
  have db := (mem_degreeClass G b 3).1 hb
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (G.neighborFinset b).card by
    rw [SimpleGraph.card_neighborFinset_eq_degree,db]; omega)
  have e := (G.mem_neighborFinset b a).1 ha
  have da := r68_cubic_neighbours_full hc hS db e
  have haL : a ∈ privateCubicSupports G := by
    apply mem_sdiff.mpr
    refine ⟨mem_filter.mpr ⟨(mem_degreeClass G a 7).2 da,?_⟩,?_⟩
    · rw [r35c_neighboursIn_card]
      have h := card_pos.mpr (show ((degreeClass G 3).filter (G.Adj a)).Nonempty from
        ⟨b,mem_filter.mpr ⟨hb,e.symm⟩⟩)
      omega
    · rw [r67_C_empty_low_excess hc hS]; simp
  have h := r35c_private_cubic_receiver G hc haL
  rw [hZ,hR,empty_union,r35c_neighboursIn_card] at h
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (({q}:Finset V).filter (G.Adj a)).card by omega)
  have hrq := mem_singleton.mp (mem_filter.mp hr).1
  have ea : G.Adj q a := hrq ▸ (mem_filter.mp hr).2.symm
  have hbR : b ∉ P.core := by
    obtain ⟨hz,hu,_⟩ := P.quartic_ends hc
    intro h
    simp only [core,mem_insert,mem_singleton] at h
    rcases h with he | he | he | he | he
    · rw [he,P.root.dx] at db; omega
    · rw [he,P.root.dy] at db; omega
    · rw [he,P.root.dh] at db; omega
    · rw [he,hz] at db; omega
    · rw [he,hu] at db; omega
  have hay : a ≠ y := by intro he; rw [he,P.root.dy] at da; omega
  have hlast := P.three_edge_ge_six_all hc hbR hay P.root.eq ea e.symm
  omega

theorem full_count_seven (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    (degreeClass G 7).card ≤ 7 := by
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
  have h := card_le_card hsub
  have h1 := card_union_le (fullNeighbours G y ∪ PrivateQuarticSupports G) (DoubleFull G)
  have h2 := card_union_le (fullNeighbours G y) (PrivateQuarticSupports G)
  rw [P.centre_full_card hc,hN] at h2
  rw [hD] at h1
  omega

end Main7A2.AuditSpecial.ResidualArms
#print axioms Main7A2.AuditSpecial.ResidualArms.singleton_five
#print axioms Main7A2.AuditSpecial.ResidualArms.mixed_pair
#print axioms Main7A2.AuditSpecial.ResidualArms.equality_profile
#print axioms Main7A2.AuditSpecial.ResidualArms.receiver_singleton
#print axioms Main7A2.AuditSpecial.ResidualArms.no_cubic
#print axioms Main7A2.AuditSpecial.ResidualArms.full_count_seven
