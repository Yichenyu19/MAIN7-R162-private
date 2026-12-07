import Main7A2.AuditR104StrongLocalBudget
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

omit P in
theorem nb_bound (A B : Finset V) (a : V)
    (hs : A.filter (G.Adj a) ⊆ B.filter (G.Adj a)) :
    neighboursIn G A a ≤ neighboursIn G B a := by
  rw [r35c_neighboursIn_card,r35c_neighboursIn_card]
  exact_mod_cast card_le_card hs

omit P in
theorem nb_card (A : Finset V) (a : V) : neighboursIn G A a ≤ (A.card:ℤ) := by
  rw [r35c_neighboursIn_card]
  exact_mod_cast card_le_card (filter_subset (G.Adj a) A)

omit P in
theorem nb_union (A B : Finset V) (a : V) :
    neighboursIn G (A ∪ B) a ≤ neighboursIn G A a + neighboursIn G B a := by
  simp only [r35c_neighboursIn_card,filter_union]
  exact_mod_cast card_union_le (A.filter (G.Adj a)) (B.filter (G.Adj a))

theorem six_degree_data (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {a : V} (ha : a = x ∨ a = h) :
    neighboursIn G (Low G) a = 0 ∧ neighboursIn G (FiveVertices G) a = 1 ∧
      neighboursIn G (degreeClass G 6) a ≤ 1 ∧ 4 ≤ neighboursIn G (degreeClass G 7) a := by
  classical
  have da : G.degree a = 6 := by rcases ha with he | he; rw [he,P.root.dx]; rw [he,P.root.dh]
  have e : G.Adj a y := by
    rcases ha with he | he
    · rw [he]; exact P.root.edge
    · rw [he]; exact P.root.eh.symm
  have heL : (Low G).filter (G.Adj a) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    have db := (mem_filter.mp hb).2
    rcases P.six_neighbour_restriction hc hS ha eb with he | he | he | he
    · rw [he,P.root.dy] at db; omega
    · rw [he,P.root.dx] at db; omega
    · rw [he,P.root.dh] at db; omega
    · omega
  have heF : (FiveVertices G).filter (G.Adj a) = {y} := by
    ext b
    constructor
    · intro hb
      obtain ⟨hb,eb⟩ := mem_filter.mp hb
      have db := (mem_filter.mp hb).2
      rcases P.six_neighbour_restriction hc hS ha eb with he | he | he | he
      · exact mem_singleton.mpr he
      · rw [he,P.root.dx] at db; omega
      · rw [he,P.root.dh] at db; omega
      · omega
    · intro hb
      have he := mem_singleton.mp hb
      subst b
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,P.root.dy⟩,e⟩
  have he6 : (degreeClass G 6).filter (G.Adj a) ⊆ ({x,h}:Finset V).erase a := by
    intro b hb
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    have db := (mem_degreeClass G b 6).1 hb
    refine mem_erase.mpr ⟨eb.ne.symm,?_⟩
    rcases P.six_neighbour_restriction hc hS ha eb with he | he | he | he
    · rw [he,P.root.dy] at db; omega
    · simp [he]
    · simp [he]
    · omega
  have he6c := card_le_card he6
  have haM : a ∈ ({x,h}:Finset V) := by rcases ha with he | he <;> simp [he]
  rw [card_erase_of_mem haM,card_pair P.root.hx.symm] at he6c
  have hL : neighboursIn G (Low G) a = 0 := by rw [r35c_neighboursIn_card,heL]; simp
  have hF : neighboursIn G (FiveVertices G) a = 1 := by rw [r35c_neighboursIn_card,heF]; simp
  have h6 : neighboursIn G (degreeClass G 6) a ≤ 1 := by rw [r35c_neighboursIn_card]; exact_mod_cast he6c
  have he := four_class_degree hc a
  rw [da,hL,hF] at he
  exact ⟨hL,hF,h6,by omega⟩

theorem pure_neighbour_bound (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {a : V} (ha : a = x ∨ a = h) :
    neighboursIn G (PureFull G) a ≤ ((ActualClean G).card:ℤ)+1 := by
  classical
  have hsub : (PureFull G).filter (G.Adj a) ⊆
      (ActualClean G ∪ {q}).filter (G.Adj a) := by
    intro b hb
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    obtain ⟨hb7,hb0⟩ := mem_filter.mp hb
    have db := (mem_degreeClass G b 7).1 hb7
    have hL := P.six_support_hits hc ha eb db
    refine mem_filter.mpr ⟨?_,eb⟩
    by_cases hy : y ∈ lowHits G b
    · have hbF : b ∈ fullNeighbours G y :=
        (mem_fullNeighbours G y b).2 ⟨((mem_lowHits G b y).1 hy).1.symm,db⟩
      rw [P.centre_full hc] at hbF
      simp only [mem_insert,mem_singleton] at hbF
      obtain ⟨hz,hu,_⟩ := P.quartic_ends hc
      have noLow {t : V} (et : G.Adj b t) (dt : G.degree t ≤ 4) : False := by
        have ht : t ∈ (Low G).filter (G.Adj b) := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dt⟩,et⟩
        have hpos := card_pos.mpr ⟨t,ht⟩
        rw [r35c_neighboursIn_card] at hb0
        omega
      rcases hbF with he | he | he
      · exact mem_union_right _ (mem_singleton.mpr he)
      · subst b; exact False.elim (noLow P.ez (by omega))
      · subst b; exact False.elim (noLow P.eu (by omega))
    · have hzero : lowHits G b = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        have ht' := hL ht
        simp only [mem_insert,mem_singleton] at ht'
        obtain ⟨et,dt⟩ := (mem_lowHits G b t).1 ht
        obtain ⟨hz,hu,_⟩ := P.quartic_ends hc
        rcases ht' with he | he | he
        · exact hy (he ▸ ht)
        · subst t
          have hp := card_pos.mpr (show ((Low G).filter (G.Adj b)).Nonempty from
            ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,et⟩⟩)
          rw [r35c_neighboursIn_card] at hb0
          omega
        · subst t
          have hp := card_pos.mpr (show ((Low G).filter (G.Adj b)).Nonempty from
            ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,et⟩⟩)
          rw [r35c_neighboursIn_card] at hb0
          omega
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,db,by simp [hzero]⟩)
  have h1 := nb_bound (G := G) _ _ a hsub
  have h2 := nb_union (G := G) (ActualClean G) {q} a
  have h3 := nb_card (G := G) (ActualClean G) a
  have h4 := nb_card (G := G) {q} a
  rw [card_singleton] at h4
  omega

/-- The full neighbours of either six root are covered by the pure,
double-low, private quartic and two specified mixed supports. -/
theorem full_neighbour_cover (hc : SevenCritical G)
    {a b : V} (ha : a = x ∨ a = h) (eb : G.Adj a b) (db : G.degree b = 7) :
    b ∈ PureFull G ∪ DoubleFull G ∪ PrivateQuarticSupports G ∪ {w,v} := by
  classical
  have hL := P.six_support_hits hc ha eb db
  obtain ⟨hz,hu,_⟩ := P.quartic_ends hc
  by_cases hy : y ∈ lowHits G b
  · have hbF := (mem_fullNeighbours G y b).2 ⟨((mem_lowHits G b y).1 hy).1.symm,db⟩
    rw [P.centre_full hc] at hbF
    simp only [mem_insert,mem_singleton] at hbF
    rcases hbF with he | he | he
    · subst b
      apply mem_union_left
      apply mem_union_left
      apply mem_union_left
      refine mem_filter.mpr ⟨(mem_degreeClass G q 7).2 db,?_⟩
      rw [r35c_neighboursIn_card]
      have hzero : (Low G).filter (G.Adj q) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨ht,et⟩ := mem_filter.mp ht
        have dt := (mem_filter.mp ht).2
        have hh := (mem_lowHits G q t).2 ⟨et,by omega⟩
        rw [P.third_private hc,mem_singleton] at hh
        rw [hh,P.root.dy] at dt
        omega
      simp [hzero]
    · exact mem_union_right _ (by simp [he])
    · exact mem_union_right _ (by simp [he])
  · have h5 : neighboursIn G (FiveVertices G) b = 0 := by
      rw [r35c_neighboursIn_card]
      have hzero : (FiveVertices G).filter (G.Adj b) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨ht,et⟩ := mem_filter.mp ht
        have dt := (mem_filter.mp ht).2
        have hm := (mem_lowHits G b t).2 ⟨et,by omega⟩
        have hm' := hL hm
        simp only [mem_insert,mem_singleton] at hm'
        rcases hm' with he | he | he
        · exact hy (he ▸ hm)
        · rw [he,hz] at dt; omega
        · rw [he,hu] at dt; omega
      simp [hzero]
    have hsplit := lowHits_split (G := G) b
    rw [h5,zero_add] at hsplit
    by_cases h0 : (lowHits G b).card = 0
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨(mem_degreeClass G b 7).2 db,by omega⟩)))
    by_cases h1 : (lowHits G b).card = 1
    · obtain ⟨t,ht⟩ := card_eq_one.mp h1
      have htM : t ∈ lowHits G b := by rw [ht]; simp
      have h := hL htM
      simp only [mem_insert,mem_singleton] at h
      have dt : G.degree t = 4 := by
        rcases h with he | he | he
        · exact False.elim (hy (he ▸ htM))
        · rw [he]; exact hz
        · rw [he]; exact hu
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,db,t,dt,ht⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨(mem_degreeClass G b 7).2 db,by omega⟩)))

theorem six_row_upper (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {a : V} (ha : a = x ∨ a = h) :
    neighboursIn G (degreeClass G 7) a ≤
      1 + 2*(ActualClean G).card + (PrivateQuarticSupports G).card + neighboursIn G {w,v} a := by
  classical
  have da : G.degree a = 6 := by rcases ha with he | he; rw [he,P.root.dx]; rw [he,P.root.dh]
  have e : G.Adj a y := by
    rcases ha with he | he
    · rw [he]; exact P.root.edge
    · rw [he]; exact P.root.eh.symm
  have hm : a ∈ MarkedSix G := mem_filter.mpr ⟨(mem_degreeClass G a 6).2 da,y,P.root.dy,e⟩
  have ⟨hL,hF,_,_⟩ := P.six_degree_data hc hS ha
  have hM := marked_row hc hm
  rw [hL,hF] at hM
  have hp := P.pure_neighbour_bound hc hS ha
  have hsub : (degreeClass G 7).filter (G.Adj a) ⊆
      (PureFull G ∪ DoubleFull G ∪ PrivateQuarticSupports G ∪ {w,v}).filter (G.Adj a) := by
    intro b hb
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨P.full_neighbour_cover hc ha eb ((mem_degreeClass G b 7).1 hb),eb⟩
  have h1 := nb_bound (G := G) _ _ a hsub
  have h2 := nb_union (G := G) (PureFull G ∪ DoubleFull G ∪ PrivateQuarticSupports G) {w,v} a
  have h3 := nb_union (G := G) (PureFull G ∪ DoubleFull G) (PrivateQuarticSupports G) a
  have h4 := nb_union (G := G) (PureFull G) (DoubleFull G) a
  have h5 := nb_card (G := G) (PrivateQuarticSupports G) a
  omega

theorem mixed_six_cap (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    neighboursIn G (degreeClass G 6) w ≤ 1 ∧ neighboursIn G (degreeClass G 6) v ≤ 1 := by
  classical
  obtain ⟨hz,hu,_⟩ := P.quartic_ends hc
  obtain ⟨hw,hv⟩ := P.arms_hits hc hS
  have hrow {a b : V} (da : G.degree a = 7) (e : G.Adj a b) (db : G.degree b = 4)
      (hcard : (lowHits G a).card = 2) : neighboursIn G (degreeClass G 6) a ≤ 1 := by
    have hfull := full_count_val G hc e
    have hsum := four_class_degree hc a
    have hs := lowHits_split (G := G) a
    rw [da] at hsum
    rw [db] at hfull
    rw [hcard] at hs
    omega
  exact ⟨hrow (P.root.arms w P.ew P.hwx P.hwh P.hwq).1 P.ez hz (by rw [hw,card_pair P.hzy]),
    hrow (P.root.arms v P.ev P.hvx P.hvh P.hvq).1 P.eu hu (by rw [hv,card_pair P.huy])⟩

theorem global_capacity (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    (8:ℤ) ≤ 4 + 4*(ActualClean G).card + 2*(PrivateQuarticSupports G).card := by
  classical
  have hx := P.six_row_upper hc hS (.inl rfl)
  have hh := P.six_row_upper hc hS (.inr rfl)
  have hxl := (P.six_degree_data hc hS (.inl rfl)).2.2.2
  have hhl := (P.six_degree_data hc hS (.inr rfl)).2.2.2
  obtain ⟨hw,hv⟩ := P.mixed_six_cap hc hS
  have hsub : ({x,h}:Finset V) ⊆ degreeClass G 6 := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with he | he
    · rw [he]; exact (mem_degreeClass G x 6).2 P.root.dx
    · rw [he]; exact (mem_degreeClass G h 6).2 P.root.dh
  have hmono := r76_edgesBetween_mono_right (G := G) hsub ({w,v}:Finset V)
  have he := edgesBetween_comm G ({x,h}:Finset V) ({w,v}:Finset V)
  unfold edgesBetween at he hmono
  rw [sum_pair P.root.hx.symm,sum_pair P.hwv] at he
  rw [sum_pair P.hwv,sum_pair P.hwv] at hmono
  omega

end Main7A2.AuditSpecial.ResidualArms
#print axioms Main7A2.AuditSpecial.ResidualArms.six_degree_data
#print axioms Main7A2.AuditSpecial.ResidualArms.pure_neighbour_bound
#print axioms Main7A2.AuditSpecial.ResidualArms.full_neighbour_cover
#print axioms Main7A2.AuditSpecial.ResidualArms.six_row_upper
#print axioms Main7A2.AuditSpecial.ResidualArms.mixed_six_cap
#print axioms Main7A2.AuditSpecial.ResidualArms.global_capacity
