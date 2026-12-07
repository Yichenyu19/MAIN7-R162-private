import Main7A2.Lean2R158AdjacentTerminal

open Main7 Finset Main7A2 Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget Main7A2.Lean1R143
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Lean2R158
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem three_full_pair_six (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y : V} (e : G.Adj x y) (dx : G.degree x=5) (dy : G.degree y=5)
    (hF : (fullNeighbours G x).card=3) :
    ∃ s, G.degree s=6 ∧ G.Adj x s := by
  classical
  let F := fullNeighbours G x
  have hyF : y∉F := fun h => by have := ((mem_fullNeighbours G x y).1 h).2; omega
  have hcard : (insert y F).card=4 := by rw [card_insert_of_notMem hyF,hF]
  obtain ⟨s,hs,hsn⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert y F).card<(G.neighborFinset x).card by rw [hcard,G.card_neighborFinset_eq_degree,dx]; decide)
  have es := (G.mem_neighborFinset x s).1 hs
  have hsy : s≠y := fun h => hsn (by simp [h])
  have hsF : s∉F := fun h => hsn (mem_insert_of_mem h)
  have hmin := r68_ordinary_min_degree hc hS s
  have hmax := hc.max_degree_le s
  have h3 : G.degree s≠3 := fun h => by have := r68_cubic_neighbours_full hc hS h es.symm; omega
  have h4 : G.degree s≠4 := fun h => r44c_no_tight45 G hc hS h dx es.symm
  have h5 : G.degree s≠5 := fun h => hsy (r100_ordinary_five_matching hc hS h dx dy es e)
  have h7 : G.degree s≠7 := fun h => hsF ((mem_fullNeighbours G x s).2 ⟨es,h⟩)
  exact ⟨s,by omega,es⟩

theorem adjacent_tail_of_counts (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y : V} (e : G.Adj x y) (dx : G.degree x=5) (dy : G.degree y=5)
    (h4 : ∀ v, G.degree v≠4) (hz : (ActualClean G).card=0)
    (hp : (ActualFiveReceivers G).card=2)
    (hx3 : (fullNeighbours G x).card=3) (hy3 : (fullNeighbours G y).card=3)
    (hcommon : ((fullNeighbours G x).filter (G.Adj y)).card=(FiveVertices G).card)
    (hsmall : (FiveVertices G).card≤3) : False := by
  classical
  let C := (fullNeighbours G x).filter (G.Adj y)
  let P := ActualFiveReceivers G
  let L := privateCubicSupports G
  let Q := degreeClass G 7
  have hPS : P⊆Q := fun q hq => (mem_degreeClass G q 7).2 (mem_filter.mp hq).2.1
  have hCS : C⊆Q := fun q hq => (mem_degreeClass G q 7).2
    ((mem_fullNeighbours G x q).1 (mem_filter.mp hq).1).2
  have hLS : L⊆Q := fun q hq => (mem_degreeClass G q 7).2 (r76_private_cubic_owner hq).1
  have hPC : Disjoint P C := by
    apply disjoint_left.mpr
    intro q hqP hqC
    obtain ⟨v,dv,_,hL⟩ := private_has_owner hqP
    have ex := ((mem_fullNeighbours G x q).1 (mem_filter.mp hqC).1).1
    have ey := (mem_filter.mp hqC).2
    have hx := (mem_lowHits G q x).2 ⟨ex.symm,by omega⟩
    have hy := (mem_lowHits G q y).2 ⟨ey.symm,by omega⟩
    rw [hL,mem_singleton] at hx hy
    exact e.ne (hx.trans hy.symm)
  have hPL : Disjoint P L := by
    apply disjoint_left.mpr
    intro q hqP hqL
    obtain ⟨v,dv,_,hL⟩ := private_has_owner hqP
    obtain ⟨_,z,dz,ez⟩ := r76_private_cubic_owner hqL
    have hzL := (mem_lowHits G q z).2 ⟨ez.symm,by omega⟩
    rw [hL,mem_singleton] at hzL
    rw [hzL] at dz
    omega
  have hCL : Disjoint C L := by
    apply disjoint_left.mpr
    intro q hqC hqL
    exact (mem_sdiff.mp (r77_five_full_in_rest hc hS dx (mem_filter.mp hqC).1)).2 hqL
  have hsub : P∪C⊆Q\L := by
    intro q hq
    rcases mem_union.mp hq with h|h
    · exact mem_sdiff.mpr ⟨hPS h,fun hh => disjoint_left.mp hPL h hh⟩
    · exact mem_sdiff.mpr ⟨hCS h,fun hh => disjoint_left.mp hCL h hh⟩
  have hrest := r77_rest_card hc hS h4
  change (Q\L).card=(FiveVertices G).card+2 at hrest
  have hEq : P∪C=Q\L := eq_of_subset_of_card_le hsub (by
    rw [card_union_of_disjoint hPC,hp,hcommon,hrest]; omega)
  have hpool : Q=L∪P∪C := by
    calc
      Q = L∪(Q\L) := (union_sdiff_of_subset hLS).symm
      _ = L∪(P∪C) := by rw [hEq]
      _ = L∪P∪C := (union_assoc _ _ _).symm
  let T : AdjacentTail G x y :=
    ⟨⟨e,dx,dy⟩,h4,hz,hp,by omega,hpool,
      three_full_pair_six hc hS e dx dy hx3,
      three_full_pair_six hc hS e.symm dy dx hy3⟩
  exact no_low_terminal hc hS h4 (T.no_cubics hc hS)

end Main7A2.Lean2R158
#print axioms Main7A2.Lean2R158.adjacent_tail_of_counts
