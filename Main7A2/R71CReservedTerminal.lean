import Main7A2.R70CMinFiveEvenTerminal
import Main7A2.CollabReserveActual
import Main7A2.AuditR94TripleOwnerEquality
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The permitted reserve vertices of the fixed A2 manuscript. -/
def ReserveFive (G : SimpleGraph V) [DecidableRel G.Adj] (q : V) : Set V :=
  {a | G.degree a=5 ∧ ∃ b, G.degree b=5 ∧ G.Adj q b ∧ b ≠ a}

/-- The full class after matching deletion is exactly the original
seven-class, if precisely one original five-vertex is exposed. -/
theorem r71c_exposed_five_full_class {M : G.Subgraph}
    [DecidableRel (G.deleteEdges M.edgeSet).Adj]
    (hc : SevenCritical G) (hm : M.IsMatching)
    {a : V} (ha : G.degree a=5) (hv : M.verts={v : V | v ≠ a}) :
    ∀ v, (G.deleteEdges M.edgeSet).degree v=6 ↔ G.degree v=7 := by
  intro v
  have h := r69c_matching_degree hm v
  have hcap := hc.max_degree_le v
  by_cases he : v=a
  · subst v
    have hn : a ∉ M.verts := by rw [hv]; simp
    simp [hn,ha] at h ⊢
    omega
  · have hh : v ∈ M.verts := by rw [hv]; exact he
    simp [hh] at h
    omega

/-- A reserved high edge and a permitted exposed five vertex
contradict the actual six-critical kernel. Density remains explicit. -/
theorem r71c_reserved_matching_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hodd : Odd (Fintype.card V)) (density : SixSupport.KernelDensity V)
    {q q' a : V} (hq : G.degree q=7) (hq' : G.degree q'=7)
    (hthree : neighboursIn G (degreeClass G 7) q=3)
    (ha : a ∈ ReserveFive G q)
    {M : G.Subgraph} (hm : M.IsMatching) (he : M.Adj q q')
    (hverts : M.verts={v : V | v ≠ a}) : False := by
  classical
  obtain ⟨ha5,b,hb5,eqb,hba⟩ := ha
  let H := G.deleteEdges M.edgeSet
  letI : DecidableRel H.Adj := Classical.decRel _
  have hcover (v : V) (hv : G.degree v=7) : v ∈ M.verts := by
    rw [hverts]
    intro h
    rw [h,ha5] at hv
    omega
  have hnear : (univ.filter (fun v : V => v ∉ M.verts)).card ≤ 1 := by
    have hh : univ.filter (fun v : V => v ∉ M.verts) = {a} := by
      ext v
      simp [hverts]
    rw [hh,card_singleton]
  have hn := r68c_min_five_odd_order_bound hc hS hmin (Nat.not_even_iff_odd.mpr hodd)
  have hk := (r69c_small_matching_critical hc hS hmin hm hcover hnear hn density).1
  have hcap (v : V) : H.degree v ≤ 6 :=
    degree_deleteMatching_le hm hc.max_degree_le hcover v
  have hfull := r71c_exposed_five_full_class hc hm ha5 hverts
  have hbM : b ∈ M.verts := by rw [hverts]; exact hba
  have hbd := r69c_matching_degree hm b
  rw [if_pos hbM,hb5] at hbd
  change H.degree b+1=5 at hbd
  have hb4 : H.degree b=4 := by omega
  have hneq : b ≠ q' := by intro hh; rw [hh,hq'] at hb5; omega
  have eb : H.Adj q b := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨eqb,?_⟩
    intro hh
    exact hneq (hm.eq_of_adj_left (SimpleGraph.Subgraph.mem_edgeSet.mp hh) he)
  have hval := hk.vizing_adjacency hcap eb
  change 7 ≤ H.degree b + ((H.neighborFinset q).filter (fun v => H.degree v=6 ∧ v ≠ b)).card at hval
  rw [hb4] at hval
  let Q := (degreeClass G 7).filter (G.Adj q)
  have hQ : Q.card=3 := by
    rw [r35c_neighboursIn_card] at hthree
    change (Q.card:ℤ)=3 at hthree
    omega
  have hqQ : q' ∈ Q := mem_filter.mpr ⟨(mem_degreeClass G q' 7).2 hq',M.adj_sub he⟩
  have hsub : (H.neighborFinset q).filter (fun v => H.degree v=6 ∧ v ≠ b) ⊆ Q.erase q' := by
    intro v hv
    obtain ⟨hvN,hv6,_⟩ := mem_filter.mp hv
    have ev := (H.mem_neighborFinset q v).1 hvN
    obtain ⟨evG,evM⟩ := SimpleGraph.deleteEdges_adj.mp ev
    have hne : v ≠ q' := by
      intro h
      subst v
      exact evM (SimpleGraph.Subgraph.mem_edgeSet.mpr he)
    exact mem_erase.mpr ⟨hne,mem_filter.mpr ⟨(mem_degreeClass G v 7).2 ((hfull v).1 hv6),evG⟩⟩
  have hh := card_le_card hsub
  rw [card_erase_of_mem hqQ,hQ] at hh
  omega

/-- The reserve-augmented perfect matching is sufficient for the
entire odd high-edge contradiction; the existence is the only
remaining matching step in this branch. -/
theorem r71c_reserve_augment_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hodd : Odd (Fintype.card V)) (density : SixSupport.KernelDensity V)
    {q q' : V} (e : G.Adj q q') (hq : G.degree q=7) (hq' : G.degree q'=7)
    (hthree : neighboursIn G (degreeClass G 7) q=3)
    (N : (Collab.reserveAugment (G.induce {v : V | v ≠ q ∧ v ≠ q'})
      {v | (v : V) ∈ ReserveFive G q}).Subgraph) (hN : N.IsPerfectMatching) : False := by
  obtain ⟨a,ha,M,hm,he,hverts⟩ := Collab.reserve_actual_from_augment e (ReserveFive G q) N hN
  exact r71c_reserved_matching_impossible hc hS hmin hodd density hq hq' hthree ha hm he hverts

end Main7A2
#print axioms Main7A2.r71c_exposed_five_full_class
#print axioms Main7A2.r71c_reserved_matching_impossible
#print axioms Main7A2.r71c_reserve_augment_impossible
