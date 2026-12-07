import Main7A2.AuditR89OrdinarySlack
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def Low : Finset V := univ.filter (fun v => G.degree v ≤ 4)
def PureFull : Finset V := (degreeClass G 7).filter (fun v => neighboursIn G (Low G) v = 0)
def DoubleFull : Finset V := (degreeClass G 7).filter (fun v => 2 ≤ neighboursIn G (Low G) v)
def PureOwned : Finset V := (PureFull G).filter (fun v => 0 < neighboursIn G (FiveVertices G) v)

variable {G}

theorem low_leg_eq {s x w : V} (hs : G.degree s = 6) (hx : G.degree x = 5) :
    TwoProjection.LowLegs G s x w = (Low G).filter (G.Adj w) := by
  ext v
  simp only [TwoProjection.LowLegs,Low,mem_filter,mem_univ,true_and,SimpleGraph.mem_neighborFinset]
  constructor
  · intro h
    exact ⟨h.2.2.2,h.1⟩
  · rintro ⟨hd,e⟩
    refine ⟨e,?_,?_,hd⟩
    · intro h
      rw [h,hs] at hd
      omega
    · intro h
      rw [h,hx] at hd
      omega

theorem pure_eq {s x : V} (hs : G.degree s = 6) (hx : G.degree x = 5) :
    TwoProjection.Pure G s x = (PureFull G).filter (G.Adj s) := by
  classical
  ext v
  simp only [TwoProjection.Pure,TwoProjection.Stems,PureFull,mem_filter,mem_erase,
    mem_degreeClass,SimpleGraph.mem_neighborFinset,low_leg_eq hs hx,r35c_neighboursIn_card]
  constructor
  · rintro ⟨⟨_,e⟩,h7,h0⟩
    exact ⟨⟨h7,by exact_mod_cast h0⟩,e⟩
  · rintro ⟨⟨h7,h0⟩,e⟩
    refine ⟨⟨?_,e⟩,h7,by exact_mod_cast h0⟩
    intro h
    rw [h,hx] at h7
    omega

theorem double_eq {s x : V} (hs : G.degree s = 6) (hx : G.degree x = 5) :
    TwoProjection.DoubleLow G s x = (DoubleFull G).filter (G.Adj s) := by
  classical
  ext v
  simp only [TwoProjection.DoubleLow,TwoProjection.Stems,DoubleFull,mem_filter,mem_erase,
    mem_degreeClass,SimpleGraph.mem_neighborFinset,low_leg_eq hs hx,r35c_neighboursIn_card]
  constructor
  · rintro ⟨⟨_,e⟩,h7,h2⟩
    exact ⟨⟨h7,by exact_mod_cast h2⟩,e⟩
  · rintro ⟨⟨h7,h2⟩,e⟩
    refine ⟨⟨?_,e⟩,h7,by exact_mod_cast h2⟩
    intro h
    rw [h,hx] at h7
    omega

theorem nonsix_eq {s x : V} (e : G.Adj s x) (hx : G.degree x = 5) :
    (TwoProjection.NonSix G s x).card + 1 =
      ((FiveVertices G).filter (G.Adj s)).card + ((Low G).filter (G.Adj s)).card := by
  classical
  let A := (FiveVertices G).filter (G.Adj s)
  let B := (Low G).filter (G.Adj s)
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro v hv hw
    have h5 := (mem_filter.mp (mem_filter.mp hv).1).2
    have h4 := (mem_filter.mp (mem_filter.mp hw).1).2
    omega
  have hxA : x ∈ A := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,e⟩
  have he : TwoProjection.NonSix G s x = (A ∪ B).erase x := by
    ext v
    simp only [TwoProjection.NonSix,TwoProjection.Stems,A,B,FiveVertices,Low,
      mem_filter,mem_erase,mem_union,mem_univ,true_and,SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨hn,ev⟩,h5⟩
      exact ⟨hn,if h : G.degree v = 5 then .inl ⟨h,ev⟩ else .inr ⟨by omega,ev⟩⟩
    · rintro ⟨hn,h⟩
      rcases h with ⟨h5,ev⟩ | ⟨h4,ev⟩
      · exact ⟨⟨hn,ev⟩,by omega⟩
      · exact ⟨⟨hn,ev⟩,by omega⟩
  rw [he,card_erase_of_mem (mem_union_left _ hxA),card_union_of_disjoint hd]
  have hp : 0 < A.card := card_pos.mpr ⟨x,hxA⟩
  change A.card + B.card - 1 + 1 = A.card + B.card
  omega

/-- The local marked row inequality on the actual degree classes,
with no choice of a particular five-owner in the conclusion. -/
theorem marked_row (hc : SevenCritical G) {s : V} (hm : s ∈ MarkedSix G) :
    neighboursIn G (FiveVertices G) s + neighboursIn G (Low G) s +
      neighboursIn G (DoubleFull G) s ≤ neighboursIn G (PureFull G) s := by
  classical
  obtain ⟨hs,y,hy,e⟩ := mem_filter.mp hm
  have hs6 := (mem_degreeClass G s 6).1 hs
  have h := TwoProjection.capacity hc e hs6 hy
  have hn := nonsix_eq e hy
  rw [pure_eq hs6 hy,double_eq hs6 hy] at h
  simp only [r35c_neighboursIn_card]
  omega

theorem marks_cover_five_edges :
    edgesBetween G (MarkedSix G) (FiveVertices G) =
      edgesBetween G (degreeClass G 6) (FiveVertices G) := by
  classical
  have hsub : MarkedSix G ⊆ degreeClass G 6 := filter_subset _ _
  have he := r76_edgesBetween_sdiff_add (G := G) hsub (FiveVertices G)
  have hzero : edgesBetween G (degreeClass G 6 \ MarkedSix G) (FiveVertices G) = 0 := by
    unfold edgesBetween
    apply sum_eq_zero
    intro v hv
    rw [r35c_neighboursIn_card]
    have h : (FiveVertices G).filter (G.Adj v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,y,(mem_filter.mp hy).2,e⟩)
    simp [h]
  omega

/-- The first, purely geometric half of the global marked-slot
inequality, summing actual incidences. -/
theorem global_marked_lower (hc : SevenCritical G) :
    edgesBetween G (FiveVertices G) (degreeClass G 6) +
      edgesBetween G (MarkedSix G) (Low G) +
      edgesBetween G (MarkedSix G) (DoubleFull G) ≤
        edgesBetween G (MarkedSix G) (PureFull G) := by
  classical
  have h := sum_le_sum (s := MarkedSix G) (fun v hv => marked_row hc hv)
  rw [sum_add_distrib,sum_add_distrib] at h
  change edgesBetween G (MarkedSix G) (FiveVertices G) +
    edgesBetween G (MarkedSix G) (Low G) +
    edgesBetween G (MarkedSix G) (DoubleFull G) ≤ edgesBetween G (MarkedSix G) (PureFull G) at h
  rw [marks_cover_five_edges,edgesBetween_comm G (degreeClass G 6) (FiveVertices G)] at h
  exact h

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.marked_row
#print axioms Main7A2.AuditSpecial.MarkedBudget.global_marked_lower
