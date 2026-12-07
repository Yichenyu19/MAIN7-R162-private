import Main7A2.Lean2EqualityNearClosedLight
import Main7A2.Lean2EqualityQuarticSaturationLight
import Main7A2.Lean2EqualityReceiptLight

/-! The actual equality terminal, independent of the historical orbit
certificates. Local proofs are inherited from R79/R80/R82 and the
already checked light saturation and cubic shave modules. -/
open Main7 Finset Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.Lean2Equality.Physical
open Main7A2.Lean1R1Physical (owners receipt clean)
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem min_degree_two (hc : SixCritical G) (v : V) : 2 ≤ G.degree v := by
  classical
  by_contra hn
  have hnone (w : V) : ¬ G.Adj v w := by
    intro e
    have h := (edge_minimal hc).adj_degree_sum_ge e
    have hw := hc.degree_le_six w
    omega
  obtain ⟨w,hw⟩ := hc.has_degree_six
  have hne : v ≠ w := by intro h; rw [h,hw] at hn; omega
  have hreach : G.Reachable v w := hc.connected.preconnected v w
  have hclosed {z : V} (h : Relation.ReflTransGen G.Adj v z) : z=v := by
    induction h with
    | refl => rfl
    | tail _ e ih => subst_vars; exact False.elim (hnone _ e)
  exact hne (hclosed ((G.reachable_iff_reflTransGen v w).1 hreach)).symm

theorem full_neighbours_two (hc : SixCritical G) (v : V) :
    2 ≤ ((G.neighborFinset v).filter (fun w => G.degree w=6)).card := by
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (G.neighborFinset v).card by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; have := min_degree_two hc v; omega)
  exact (edge_minimal hc).two_full_neighbours_of_nonisolated hc.degree_le_six
    ⟨w,(G.mem_neighborFinset v w).1 hw⟩


theorem excess_layers (hc : SixCritical G) :
    2*edgeCount G-5*vertexCount (V := V) =
      ((layer G 6).card:ℤ)-3*(layer G 2).card-2*(layer G 3).card-(layer G 4).card := by
  classical
  rw [← inducedExcess_univ_eq_twice_edges_sub G 5]
  unfold inducedExcess
  simp only [neighboursIn_univ]
  have hp (v : V) : (G.degree v:ℤ)-5 =
      (if G.degree v=6 then (1:ℤ) else 0) -
      (if G.degree v=2 then 3 else 0) -
      (if G.degree v=3 then 2 else 0) -
      (if G.degree v=4 then 1 else 0) := by
    have h1 := min_degree_two hc v
    have h2 := hc.degree_le_six v
    split_ifs <;> omega
  simp_rw [hp]
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← sum_filter,← sum_filter,← sum_filter,← sum_filter]
  simp [layer]
  ring


/-- Every full support of a quartic with exactly two full neighbours
is private among all vertices of degree at most four. -/
theorem quartic_two_full_private (hc : SixCritical G) {a : V}
    (ha : G.degree a=4) (hf : (fullRow G a).card=2) :
    ∀ q ∈ fullRow G a, ∀ z, G.Adj q z → G.degree z≤4 → z=a := by
  classical
  have hN : (G.neighborFinset a).card=4 := by rw [SimpleGraph.card_neighborFinset_eq_degree,ha]
  obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card
    (show (fullRow G a).card < (G.neighborFinset a).card by omega)
  have e := (G.mem_neighborFinset a b).1 hb
  have hb6 : G.degree b≠6 := fun h => hbn (mem_filter.mpr ⟨hb,h⟩)
  have hsum := (edge_minimal hc).adj_degree_sum_ge e
  have hval := (edge_minimal hc).vizing_adjacency hc.degree_le_six e
  have hs : (G.neighborFinset a).filter (fun w => G.degree w=6 ∧ w≠b) ⊆ fullRow G a :=
    fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2.1⟩
  have hh := card_le_card hs
  have hb5 : G.degree b=5 := by have h := hc.degree_le_six b; omega
  have hgood := r99_nearGoodSix_any G (edge_minimal hc) hc.degree_le_six e.symm
    (by omega : G.degree b≤5) (by omega : G.degree a≤5) (by omega)
  have hsub : GoodSixSlots G a b ⊆ fullRow G a := by
    intro q hq
    obtain ⟨hqN,_,hq6,_⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hqN,hq6⟩
  have he : GoodSixSlots G a b=fullRow G a := eq_of_subset_of_card_le hsub (by omega)
  intro q hq z eqz hz
  by_contra hn
  have hzb : z≠b := by intro h; rw [h,hb5] at hz; omega
  have h := (mem_filter.mp (he.symm ▸ hq)).2.2.2 z hn hzb eqz
  omega


/-- A 4--5 root with three full neighbours has at most one shared
full support, even when sharing is measured across all low degrees. -/
theorem quartic_three_full_shared_unique (hc : SixCritical G)
    {a b q z : V} (ha : G.degree a=4) (hb : G.degree b=5)
    (e : G.Adj b a) (hf : (fullRow G a).card=3)
    (hq : q∈fullRow G a) (ez : G.Adj q z) (hz : G.degree z≤4)
    (hza : z≠a) :
    ∀ p ∈ (fullRow G a).erase q, ∀ w, G.Adj p w → G.degree w≤4 → w=a := by
  classical
  have hgood := r99_nearGoodSix_any G (edge_minimal hc) hc.degree_le_six e
    (by omega : G.degree b≤5) (by omega : G.degree a≤5) (by omega)
  have hzb : z≠b := by intro h; rw [h,hb] at hz; omega
  have hn : q∉GoodSixSlots G a b := by
    intro h
    have hh := (mem_filter.mp h).2.2.2 z hza hzb ez
    omega
  have hsub : GoodSixSlots G a b ⊆ (fullRow G a).erase q := by
    intro p hp
    obtain ⟨hpN,_,hp6,_⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨fun he => hn (he ▸ hp),mem_filter.mpr ⟨hpN,hp6⟩⟩
  have he : GoodSixSlots G a b=(fullRow G a).erase q :=
    eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hq,hf]; omega)
  intro p hp w epw hw
  by_contra hwa
  have hwb : w≠b := by intro h; rw [h,hb] at hw; omega
  have hh := (mem_filter.mp (he.symm ▸ hp)).2.2.2 w hwa hwb epw
  omega


/-- A four-four edge permits only its own two owners at any
full support of an endpoint. -/
theorem four_pair_support_private (hc : SixCritical G) {a b q z : V}
    (ha : G.degree a=4) (hb : G.degree b=4) (e : G.Adj b a)
    (hq : G.degree q=6) (f : G.Adj a q) (g : G.Adj q z)
    (hz : G.degree z≤4) : z=a ∨ z=b := by
  by_contra hn
  push Not at hn
  have hbq : b≠q := by intro h; rw [h,hq] at hb; omega
  obtain ⟨φ⟩ := (edge_minimal hc).colour_delete_edge e
  have h := tight_path_full_of_second_nonfull (edge_minimal hc).uncolourable e
    (by omega : G.degree b+G.degree a=6+2) (by omega : G.degree a<6)
    hbq hn.2.symm hn.1.symm f g.symm φ
  omega



/-- VAL capacity in the actual mixed low-owner set. -/
theorem owner_capacity (hc : SixCritical G) (q : V) :
    (owners G q).card≤3 ∧
      (∀ a∈owners G q, G.degree a=3 → (owners G q).card≤2) := by
  let F := fullRow G q
  let O := owners G q
  have hdis : Disjoint F O := by
    apply disjoint_left.mpr
    intro v hf ho
    have hd := (mem_filter.mp hf).2
    have hl := (owner_mem.mp ho).2
    omega
  have hsub : F∪O⊆G.neighborFinset q := by
    apply union_subset
    · exact filter_subset _ _
    · intro v hv
      exact (G.mem_neighborFinset q v).2 (owner_mem.mp hv).1
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdis,G.card_neighborFinset_eq_degree] at hcard
  have hcap := hc.degree_le_six q
  have hval (a : V) (ha : a∈O) : 7≤G.degree a+F.card := by
    have hv := (edge_minimal hc).vizing_adjacency hc.degree_le_six (owner_mem.mp ha).1
    have hs : (G.neighborFinset q).filter (fun v => G.degree v=6 ∧ v≠a)⊆F :=
      fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.1⟩
    have h := card_le_card hs
    omega
  change O.card≤3 ∧ (∀ a∈O, G.degree a=3 → O.card≤2)
  constructor
  · by_cases hz : O.card=0
    · omega
    obtain ⟨a,ha⟩ := card_pos.mp (show 0<O.card by omega)
    have hv := hval a ha
    have hd := (owner_mem.mp ha).2
    omega
  · intro a ha hd
    have hv := hval a ha
    omega

private theorem owner_one_of_private {a q : V} (ha : G.degree a=4)
    (e : G.Adj a q)
    (hpriv : ∀ z, G.Adj q z → G.degree z≤4 → z=a) :
    (owners G q).card=1 := by
  have hsub : owners G q⊆{a} := by
    intro z hz
    obtain ⟨ez,hd⟩ := owner_mem.mp hz
    exact mem_singleton.mpr (hpriv z ez (by omega))
  have hle := card_le_card hsub
  simp only [card_singleton] at hle
  have hlo := card_pos.mpr ⟨a,owner_mem.mpr ⟨e.symm,Or.inr ha⟩⟩
  omega

/-- The actual quartic-local shape interface, fully discharged. -/
theorem quartic_receipt_local_proved (hc : SixCritical G) : QuarticReceiptLocal G := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha
    exact full_neighbours_two hc a
  · intro a ha q hq
    exact (owner_capacity hc q).1
  · intro a ha hf q hq
    exact owner_one_of_private ha
      ((G.mem_neighborFinset a q).1 (mem_filter.mp hq).1)
      (quartic_two_full_private hc ha hf q hq)
  · intro a ha q hq hq3 p hp hpq
    have eq : G.Adj a q := (G.mem_neighborFinset a q).1 (mem_filter.mp hq).1
    have hq6 := (mem_filter.mp hq).2
    have ham : a∈owners G q := owner_mem.mpr ⟨eq.symm,Or.inr ha⟩
    have hrest : ((owners G q).erase a).card=2 := by
      rw [card_erase_of_mem ham,hq3]
    obtain ⟨s,t,hst,hpair⟩ := card_eq_two.mp hrest
    have hs : s∈(owners G q).erase a := by rw [hpair]; simp
    have ht : t∈(owners G q).erase a := by rw [hpair]; simp
    obtain ⟨hsa,hsm⟩ := mem_erase.mp hs
    obtain ⟨hta,htm⟩ := mem_erase.mp ht
    obtain ⟨es,hs34⟩ := owner_mem.mp hsm
    obtain ⟨et,ht34⟩ := owner_mem.mp htm
    let S : SixQuarticSaturation G q a s t :=
      ⟨eq.symm,hq6,ha,by omega,by omega,hst,
        fanRoot_spoke_iff.mpr ⟨es,hsa⟩,fanRoot_spoke_iff.mpr ⟨et,hta⟩⟩
    have ep : G.Adj a p := (G.mem_neighborFinset a p).1 (mem_filter.mp hp).1
    have hp6 := (mem_filter.mp hp).2
    apply owner_one_of_private ha ep
    intro z ez hz
    by_contra hne
    exact six_quartic_saturated_private hc S ep hp6 hpq ez hne hz

def tightCubics (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (layer G 3).filter (fun a => (fullRow G a).card=2)

theorem all_loose_row (hc : SixCritical G) (ht : (tightCubics G).card=0)
    (a : V) (ha : G.degree a=3) : (fullRow G a).card=3 := by
  have hlo : 2≤(fullRow G a).card := full_neighbours_two hc a
  have hhi := card_le_card (filter_subset (fun q => G.degree q=6) (G.neighborFinset a))
  rw [SimpleGraph.card_neighborFinset_eq_degree,ha] at hhi
  change (fullRow G a).card≤3 at hhi
  by_contra hn
  have hrow : (fullRow G a).card=2 := by omega
  have hmem : a∈tightCubics G := mem_filter.mpr ⟨(mem_layer G a 3).2 ha,hrow⟩
  have hp := card_pos.mpr ⟨a,hmem⟩
  omega

/-- COMPLETE equality-domain terminal on actual SixCritical G.
Only the two explicitly assigned lean1 local R1 receipt bounds
remain as input; no extra local graph hypotheses or order premise. -/
theorem equality_four_low_impossible (hc : SixCritical G)
    (h2 : (layer G 2).card=0)
    (h3 : 0<(layer G 3).card)
    (hT : (tightCubics G).card=0)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    (hlow : (layer G 3).card+(layer G 4).card=4)
    (hr3 : ∀ a∈layer G 3, 15≤receipt G a)
    (hr4 : ∀ a∈layer G 4, 9≤receipt G a) : False := by
  have hmin (v : V) : 3≤G.degree v := by
    have hm := min_degree_two hc v
    by_contra hn
    have hd : G.degree v=2 := by omega
    have hp := card_pos.mpr ⟨v,(mem_layer G v 2).2 hd⟩
    omega
  have he := excess_layers hc
  have hfull : (layer G 6).card≤2*(layer G 3).card+(layer G 4).card+2 := by omega
  have hloose := all_loose_row hc hT
  apply four_low_receipt_terminal hc (edge_minimal hc) ?_ ?_ ?_
    (quartic_receipt_local_proved hc) hmin hloose h3 hlow hfull hr3 hr4 ?_
  · intro a b q z ha hb e hf hq ez hz hza
    exact quartic_three_full_shared_unique hc ha hb e hf hq ez hz hza
  · intro a b q z ha hb e hq f g hz
    exact four_pair_support_private hc ha hb e hq f g hz
  · intro x y z w hx hy hz hw hxz e l g f
    exact lean1_shared_no_triangle hc hx hy hz hw hxz e l g f
  · intro hC h3' h4'
    have cover (q : V) (hq : G.degree q=6) : ∃ a, G.degree a=3 ∧ G.Adj a q := by
      obtain ⟨a,e,hd⟩ := zero_clean_cover hmin hC hq
      rcases hd with hd|hd
      · exact ⟨a,hd,e.symm⟩
      · have hp := card_pos.mpr ⟨a,(mem_layer G a 4).2 hd⟩
        omega
    exact lean1_pure_cubic_bad_impossible hc hloose cover
      (by omega) (by omega) (by omega)

end Main7A2.Lean2Equality.Physical
#print axioms Main7A2.Lean2Equality.Physical.quartic_three_full_shared_unique
#print axioms Main7A2.Lean2Equality.Physical.four_pair_support_private
#print axioms Main7A2.Lean2Equality.Physical.quartic_receipt_local_proved
#print axioms Main7A2.Lean2Equality.Physical.equality_four_low_impossible
