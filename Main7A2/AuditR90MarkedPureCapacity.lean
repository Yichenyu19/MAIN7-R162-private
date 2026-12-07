import Main7A2.AuditR90MarkedRows
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem pure_owned_partition :
    PureFull G = ActualClean G ∪ PureOwned G := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨hv7,hlo⟩ := mem_filter.mp hv
    have hd := (mem_degreeClass G v 7).1 hv7
    by_cases h : 0 < neighboursIn G (FiveVertices G) v
    · exact mem_union_right _ (mem_filter.mpr ⟨hv,h⟩)
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hd,?_⟩)
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨e,hl⟩ := (mem_lowHits G v u).1 hu
      by_cases h5 : G.degree u = 5
      · have hh : u ∈ (FiveVertices G).filter (G.Adj v) :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h5⟩,e⟩
        have hc := card_pos.mpr ⟨u,hh⟩
        rw [r35c_neighboursIn_card] at h
        omega
      · have hh : u ∈ (Low G).filter (G.Adj v) :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,e⟩
        have hc := card_pos.mpr ⟨u,hh⟩
        rw [r35c_neighboursIn_card] at hlo
        omega
  · intro hv
    rcases mem_union.mp hv with hc | hp
    · obtain ⟨_,h7,hl⟩ := mem_filter.mp hc
      refine mem_filter.mpr ⟨(mem_degreeClass G v 7).2 h7,?_⟩
      rw [r35c_neighboursIn_card]
      have he : (Low G).filter (G.Adj v) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        have h := (mem_lowHits G v u).2 ⟨(mem_filter.mp hu).2,by
          have h := (mem_filter.mp (mem_filter.mp hu).1).2
          omega⟩
        have hpos := card_pos.mpr ⟨u,h⟩
        omega
      simp [he]
    · exact (mem_filter.mp hp).1

theorem clean_owned_disjoint : Disjoint (ActualClean G) (PureOwned G) := by
  classical
  apply disjoint_left.mpr
  intro v hv hw
  have hp := (mem_filter.mp hw).2
  rw [r35c_neighboursIn_card] at hp
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((FiveVertices G).filter (G.Adj v)).card by omega)
  have huL := (mem_lowHits G v u).2 ⟨(mem_filter.mp hu).2,by
    have h := (mem_filter.mp (mem_filter.mp hu).1).2
    omega⟩
  have h := card_pos.mpr ⟨u,huL⟩
  have he := (mem_filter.mp hv).2.2
  omega

/-- Physical three-way disjoint slot count at a full vertex. -/
theorem full_row_capacity {v : V} (hv : G.degree v = 7) :
    neighboursIn G (MarkedSix G) v + neighboursIn G (FiveVertices G) v +
      neighboursIn G (degreeClass G 7) v ≤ 7 := by
  classical
  let A := (MarkedSix G).filter (G.Adj v)
  let B := (FiveVertices G).filter (G.Adj v)
  let C := (degreeClass G 7).filter (G.Adj v)
  have ha (u : V) (hu : u ∈ A) : G.degree u = 6 :=
    (mem_degreeClass G u 6).1 (mem_filter.mp (mem_filter.mp hu).1).1
  have hb (u : V) (hu : u ∈ B) : G.degree u = 5 :=
    (mem_filter.mp (mem_filter.mp hu).1).2
  have hc (u : V) (hu : u ∈ C) : G.degree u = 7 :=
    (mem_degreeClass G u 7).1 (mem_filter.mp hu).1
  have hd : Disjoint A B := disjoint_left.mpr (fun u hu hw => by
    have h := ha u hu
    have h' := hb u hw
    omega)
  have hd' : Disjoint (A ∪ B) C := disjoint_left.mpr (fun u hu hw => by
    have h := hc u hw
    rcases mem_union.mp hu with h' | h'
    · have hh := ha u h'
      omega
    · have hh := hb u h'
      omega)
  have hsub : A ∪ B ∪ C ⊆ G.neighborFinset v := by
    intro u hu
    rcases mem_union.mp hu with hu | hu
    · rcases mem_union.mp hu with hu | hu
      · exact (G.mem_neighborFinset v u).2 (mem_filter.mp hu).2
      · exact (G.mem_neighborFinset v u).2 (mem_filter.mp hu).2
    · exact (G.mem_neighborFinset v u).2 (mem_filter.mp hu).2
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd',card_union_of_disjoint hd,SimpleGraph.card_neighborFinset_eq_degree,hv] at h
  simp only [r35c_neighboursIn_card]
  change (A.card:ℤ) + B.card + C.card ≤ 7
  omega

theorem clean_marked_cap (hc : SevenCritical G) {v : V} (hv : v ∈ ActualClean G) :
    neighboursIn G (MarkedSix G) v ≤ 5 := by
  classical
  have h7 := (mem_filter.mp hv).2.1
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (G.neighborFinset v).card by
    rw [SimpleGraph.card_neighborFinset_eq_degree,h7]; decide)
  have h := full_count_two G hc ((G.mem_neighborFinset v u).1 hu)
  have h' := full_row_capacity h7
  have h0 : 0 ≤ neighboursIn G (FiveVertices G) v := by rw [r35c_neighboursIn_card]; positivity
  omega

theorem owned_marked_cap (hc : SevenCritical G) {v : V} (hv : v ∈ PureOwned G) :
    neighboursIn G (MarkedSix G) v + neighboursIn G (FiveVertices G) v ≤ 4 := by
  classical
  have h7 := (mem_degreeClass G v 7).1 (mem_filter.mp (mem_filter.mp hv).1).1
  have hpos := (mem_filter.mp hv).2
  rw [r35c_neighboursIn_card] at hpos
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((FiveVertices G).filter (G.Adj v)).card by omega)
  have h := full_count_val G hc (mem_filter.mp hu).2
  have h5 := (mem_filter.mp (mem_filter.mp hu).1).2
  have h' := full_row_capacity h7
  omega

/-- The pure capacity C=5z+4 n_p-L_p, on actual graph sets. -/
theorem global_pure_upper (hc : SevenCritical G) :
    edgesBetween G (MarkedSix G) (PureFull G) ≤
      5*((ActualClean G).card:ℤ) + 4*((PureOwned G).card:ℤ) -
        edgesBetween G (PureOwned G) (FiveVertices G) := by
  classical
  have h1 := sum_le_sum (s := ActualClean G) (fun v hv => clean_marked_cap hc hv)
  have h2 := sum_le_sum (s := PureOwned G) (fun v hv => owned_marked_cap hc hv)
  rw [sum_add_distrib] at h2
  simp only [sum_const,nsmul_eq_mul] at h1 h2
  change edgesBetween G (ActualClean G) (MarkedSix G) ≤ _ at h1
  change edgesBetween G (PureOwned G) (MarkedSix G) +
    edgesBetween G (PureOwned G) (FiveVertices G) ≤ _ at h2
  rw [edgesBetween_comm G,pure_owned_partition]
  unfold edgesBetween
  rw [sum_union clean_owned_disjoint]
  change edgesBetween G (ActualClean G) (MarkedSix G) + edgesBetween G (PureOwned G) (MarkedSix G) ≤
    5*((ActualClean G).card:ℤ) + 4*((PureOwned G).card:ℤ) - edgesBetween G (PureOwned G) (FiveVertices G)
  omega

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.pure_owned_partition
#print axioms Main7A2.AuditSpecial.MarkedBudget.full_row_capacity
#print axioms Main7A2.AuditSpecial.MarkedBudget.global_pure_upper
