import Main7A2.R78CBoundedDensity
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2
open AuditSpecial
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The terminal VAL contradiction depends only on the actual
edge-minimal host, not on any particular density input. -/
theorem r78c_reserved_host_impossible (hc : SevenCritical G)
    {q q' a : V} (hq' : G.degree q'=7)
    (hthree : neighboursIn G (degreeClass G 7) q=3)
    (ha : a ∈ ReserveFive G q)
    {M : G.Subgraph} (hm : M.IsMatching) (he : M.Adj q q')
    (hverts : M.verts={v : V | v ≠ a})
    [DecidableRel (G.deleteEdges M.edgeSet).Adj]
    (hk : EdgeMinimalObstruction (G.deleteEdges M.edgeSet) 6) : False := by
  classical
  obtain ⟨ha5,b,hb5,eqb,hba⟩ := ha
  let H := G.deleteEdges M.edgeSet
  have hcover (v : V) (hv : G.degree v=7) : v ∈ M.verts := by
    rw [hverts]
    intro h
    rw [h,ha5] at hv
    omega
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


theorem r78c_small_odd (hc : SevenCritical G) (hS : defectSum G≤2)
    (hmin : ∀ v, 5≤G.degree v) (hodd : Odd (Fintype.card V))
    (density : LMZ18Ten.{u}) : False := by
  classical
  obtain ⟨q,q',e,hq,hq',hchoose⟩ := r75c_choose_high_edge hc hS hmin hodd
  obtain ⟨N,hN⟩ := r76c_reserve_augment_exists hc hS hmin hodd e hq hq' hchoose
  obtain ⟨a,ha,M,hm,he,hverts⟩ := Collab.reserve_actual_from_augment e (ReserveFive G q) N hN
  let H := G.deleteEdges M.edgeSet
  letI : DecidableRel H.Adj := Classical.decRel _
  have ha5 : G.degree a=5 := ha.1
  have hcover (v : V) (hv : G.degree v=7) : v ∈ M.verts := by
    rw [hverts]
    intro h
    rw [h,ha5] at hv
    omega
  have hnear : (univ.filter (fun v : V => v ∉ M.verts)).card≤1 := by
    have hh : univ.filter (fun v : V => v ∉ M.verts) = {a} := by
      ext v
      simp [hverts]
    rw [hh,card_singleton]
  obtain ⟨F,hFH,hF⟩ := exists_obstruction_deleteMatching hm hc.no_seven_colour
  letI : DecidableRel F.Adj := Classical.decRel _
  have hcap (v : V) : H.degree v≤6 :=
    degree_deleteMatching_le hm hc.max_degree_le hcover v
  have hfull (v : V) (hv : H.degree v=6) : G.degree v=7 :=
    (r71c_exposed_five_full_class hc hm ha5 hverts v).mp hv
  have hd := r78c_actual_kernel_density hc hS hmin density hFH hF hcap hfull
  have hn := r68c_min_five_odd_order_bound hc hS hmin (Nat.not_even_iff_odd.mpr hodd)
  obtain ⟨hEq,_,_⟩ := r69c_small_kernel_eq_host hc hS hmin hm hcover hnear hn hFH hF hd
  have hk : EdgeMinimalObstruction H 6 := by
    change EdgeMinimalObstruction (G.deleteEdges M.edgeSet) 6
    exact hEq ▸ hF
  exact r78c_reserved_host_impossible hc hq' hq.2.1 ha hm he hverts hk

/-- The whole minimum-five proof now requires density only for
six-critical graphs with at most 18 vertices and 10 full vertices. -/
theorem r78c_min_five_small_density (hc : SevenCritical G)
    (hS : defectSum G≤2) (hmin : ∀ v, 5≤G.degree v)
    (density : LMZ18Ten.{u}) : False := by
  rcases r68c_min_five_dichotomy hc hS hmin with hn | ⟨hw,hind⟩
  · by_cases he : Even (Fintype.card V)
    · exact r78c_small_even hc hS hmin hn he density
    · exact r78c_small_odd hc hS hmin (Nat.not_even_iff_odd.mp he) density
  · apply r78c_large_even hc hS hmin _ hind density
    intro v hv
    have hp := card_pos.mpr (show (degreeClass G 6).Nonempty from
      ⟨v,(mem_degreeClass G v 6).2 hv⟩)
    omega

/-- The exact outstanding low-degree terminal uses only actual
mixed five/low counterexamples, not arbitrary graphs. -/
theorem r78c_main7_of_bounded_density_and_mixed (hc : SevenCritical G)
    (density : LMZ18Ten.{u})
    (mixed : defectSum G=2 → (FiveVertices G).Nonempty →
      ((degreeClass G 3).Nonempty ∨ (degreeClass G 4).Nonempty) → False) :
    3 * vertexCount (V := V) + 2 ≤ edgeCount G := by
  by_contra hn
  have hbad : edgeCount G < 3*vertexCount (V := V)+2 := by omega
  have h := r51c_remaining_counterexample G hc hbad
  by_cases hm : ∀ v, 5≤G.degree v
  · exact r78c_min_five_small_density hc (by have hh := h.1; omega) hm density
  · push Not at hm
    obtain ⟨v,hv⟩ := hm
    have hl := h.2.1 v
    have h3 : G.degree v=3 ∨ G.degree v=4 := by omega
    rcases h3 with h3 | h4
    · exact mixed h.1 h.2.2.1 (Or.inl ⟨v,(mem_degreeClass G v 3).2 h3⟩)
    · exact mixed h.1 h.2.2.1 (Or.inr ⟨v,(mem_degreeClass G v 4).2 h4⟩)

end Main7A2
#print axioms Main7A2.r78c_reserved_host_impossible
#print axioms Main7A2.r78c_small_odd
#print axioms Main7A2.r78c_min_five_small_density
#print axioms Main7A2.r78c_main7_of_bounded_density_and_mixed
