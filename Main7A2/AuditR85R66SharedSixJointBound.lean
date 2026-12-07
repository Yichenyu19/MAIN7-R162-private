import Main7A2.AuditR84R66PaletteBoundaryClosed
open Main7 Finset Main7.ProperEdgeColouring Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Shared-six joint restoration with no second-six-neighbour
hypothesis. The actual root table is selected by the charge
boundary theorem, then the physical joint theorem is applied. -/
theorem r85_shared_six_two_rows_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s x y p q : V} (ex : G.Adj s x) (ey : G.Adj s y)
    (hs : G.degree s = 6) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hxy : x ≠ y) (hind : ¬ G.Adj x y)
    (ep : G.Adj x p) (hps : p ≠ s) (eq : G.Adj x q) (hqs : q ≠ s)
    (hpq : p ≠ q) (hp : G.Adj y p ∨ G.degree p < 7)
    (hq : G.Adj y q ∨ G.degree q < 7) : False := by
  classical
  have f : (FanRoot G s x).Adj s y :=
    (fanRoot_adj_of_ne ey.symm ey.ne.symm hxy.symm).symm
  obtain ⟨φ,hφ⟩ := r84_shared_six_common_table hc hS ex hs hx hy hxy.symm f
  obtain ⟨T,z,hT⟩ := r80_oneSlot_from_root hc ex ey hs hx hy hxy hind φ f hφ
  have hpT : T.Counted p := hp.elim Or.inl (T.nonfull_counted ep hps)
  have hqT : T.Counted q := hq.elim Or.inl (T.nonfull_counted eq hqs)
  exact T.joint_restoration hc ex.symm ey.symm hind hT ep hps eq hqs hpq hpT hqT

/-- The actual set of all common or nonfull neighbours is
bounded by two (including the shared six itself). -/
theorem r85_shared_six_counted_le_two (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s x y : V} (ex : G.Adj x s) (ey : G.Adj y s)
    (hs : G.degree s = 6) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hxy : x ≠ y) (hind : ¬ G.Adj x y) :
    ((G.neighborFinset x).filter (fun v => G.Adj y v ∨ G.degree v < 7)).card ≤ 2 := by
  classical
  let A := (G.neighborFinset x).filter (fun v => G.Adj y v ∨ G.degree v < 7)
  have hsA : s ∈ A := mem_filter.mpr ⟨(G.mem_neighborFinset x s).2 ex,.inl ey⟩
  have hcard : (A.erase s).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    by_contra hn
    obtain ⟨hps,hpA⟩ := mem_erase.mp hp
    obtain ⟨hqs,hqA⟩ := mem_erase.mp hq
    obtain ⟨hpN,hpC⟩ := mem_filter.mp hpA
    obtain ⟨hqN,hqC⟩ := mem_filter.mp hqA
    exact r85_shared_six_two_rows_impossible hc hS ex.symm ey.symm hs hx hy hxy hind
      ((G.mem_neighborFinset x p).1 hpN) hps ((G.mem_neighborFinset x q).1 hqN) hqs hn hpC hqC
  rw [card_erase_of_mem hsA] at hcard
  change A.card ≤ 2
  omega

/-- Exact second inequality in R66 ordinary-shared-six. The
summands count disjoint sets of physical neighbours. -/
theorem r85_shared_six_common_nonfull_bound (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s x y : V} (ex : G.Adj x s) (ey : G.Adj y s)
    (hs : G.degree s = 6) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hxy : x ≠ y) (hind : ¬ G.Adj x y) :
    ((fullNeighbours G x).filter (G.Adj y)).card +
      ((G.neighborFinset x).filter (fun v => G.degree v ≠ 7)).card ≤ 2 := by
  classical
  let P := (fullNeighbours G x).filter (G.Adj y)
  let N := (G.neighborFinset x).filter (fun v => G.degree v ≠ 7)
  let A := (G.neighborFinset x).filter (fun v => G.Adj y v ∨ G.degree v < 7)
  have hd : Disjoint P N := by
    apply disjoint_left.mpr
    intro v hv hn
    exact (mem_filter.mp hn).2 ((mem_fullNeighbours G x v).1 (mem_filter.mp hv).1).2
  have he : P ∪ N = A := by
    ext v
    constructor
    · intro hv
      rcases mem_union.mp hv with hp | hn
      · obtain ⟨hF,eyv⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨(G.mem_neighborFinset x v).2 ((mem_fullNeighbours G x v).1 hF).1,.inl eyv⟩
      · obtain ⟨hvN,hv7⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨hvN,.inr (by have h := hc.max_degree_le v; omega)⟩
    · intro hv
      obtain ⟨hvN,hvC⟩ := mem_filter.mp hv
      by_cases hv7 : G.degree v = 7
      · have hev : G.Adj y v := hvC.elim id (fun h => False.elim (by omega))
        exact mem_union_left _ (mem_filter.mpr ⟨(mem_fullNeighbours G x v).2
          ⟨(G.mem_neighborFinset x v).1 hvN,hv7⟩,hev⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hvN,hv7⟩)
  have h := r85_shared_six_counted_le_two hc hS ex ey hs hx hy hxy hind
  change A.card ≤ 2 at h
  rw [← he,card_union_of_disjoint hd] at h
  exact h

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r85_shared_six_two_rows_impossible
#print axioms Main7A2.AuditSpecial.r85_shared_six_counted_le_two
#print axioms Main7A2.AuditSpecial.r85_shared_six_common_nonfull_bound
