import Main7A2.Lean1CubicPrivateLight
import Main7A2.Lean1SmallOneOneClosed
import Main7A2.Lean1PureTwoClosedLight
open Main7 Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.Lean1R1Physical
open Main7A2.Lean2Equality.Physical
  (tightCubics min_degree_two full_neighbours_two excess_layers all_loose_row edge_minimal
   owner_mem zero_clean_cover lean1_pure_cubic_bad_impossible equality_four_low_impossible)
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem min_three_of_zero_two (hc : SixCritical G) (h2 : (layer G 2).card=0) :
    ∀ v, 3≤G.degree v := by
  intro v
  have hm := min_degree_two hc v
  by_contra hn
  have hd : G.degree v=2 := by omega
  have hp := card_pos.mpr (show (layer G 2).Nonempty from ⟨v,mem_filter.mpr ⟨mem_univ _,hd⟩⟩)
  omega

theorem bad_density_full_bound (hc : SixCritical G) (h2 : (layer G 2).card=0)
    (hb : 2*edgeCount G-5*vertexCount (V:=V)≤2) :
    (layer G 6).card≤2*(layer G 3).card+(layer G 4).card+2 := by
  have he := excess_layers hc
  change 2*edgeCount G-5*vertexCount (V:=V)=
    ((layer G 6).card:ℤ)-3*(layer G 2).card-2*(layer G 3).card-(layer G 4).card at he
  omega

theorem all_loose_charge_bound (hc : SixCritical G)
    (h2 : (layer G 2).card=0) (hT : (tightCubics G).card=0)
    (hb : 2*edgeCount G-5*vertexCount (V:=V)≤2) :
    (layer G 3).card+(layer G 4).card+2*(clean G).card≤4 :=
  all_loose_charge_with_bonus G (min_three_of_zero_two hc h2)
    (fun a ha => loose_cubic_receipt_fifteen hc hT (mem_filter.mp ha).2)
    (fun a ha => quartic_receipt_nine hc (mem_filter.mp ha).2)
    (bad_density_full_bound hc h2 hb)

/-- Full equality domain, now with both actual R1 receipt lower
bounds discharged and the lean2 terminal reused. -/
theorem all_loose_four_low_closed (hc : SixCritical G)
    (h2 : (layer G 2).card=0) (hT : (tightCubics G).card=0)
    (h3 : 0<(layer G 3).card) (h4sum : (layer G 3).card+(layer G 4).card=4)
    (hb : 2*edgeCount G-5*vertexCount (V:=V)≤2) : False :=
  equality_four_low_impossible hc h2 h3 hT hb h4sum
    (fun a ha => loose_cubic_receipt_fifteen hc hT (mem_filter.mp ha).2)
    (fun a ha => quartic_receipt_nine hc (mem_filter.mp ha).2)

theorem all_loose_three_pure_closed (hc : SixCritical G)
    (h2 : (layer G 2).card=0) (hT : (tightCubics G).card=0)
    (h3 : (layer G 3).card=3) (h4 : (layer G 4).card=0)
    (hb : 2*edgeCount G-5*vertexCount (V:=V)≤2) : False := by
  have hC := all_loose_charge_bound hc h2 hT hb
  have hz : (clean G).card=0 := by omega
  have cover (q : V) (hq : G.degree q=6) : ∃ a, G.degree a=3 ∧ G.Adj a q := by
    obtain ⟨a,e,hd⟩ := zero_clean_cover (min_three_of_zero_two hc h2) hz hq
    rcases hd with hd|hd
    · exact ⟨a,hd,e.symm⟩
    · have hp := card_pos.mpr (show (layer G 4).Nonempty from ⟨a,mem_filter.mpr ⟨mem_univ _,hd⟩⟩)
      omega
  have hq := bad_density_full_bound hc h2 hb
  apply lean1_pure_cubic_bad_impossible hc (all_loose_row hc hT) cover
  · exact h3.symm ▸ (by decide : 3≤3)
  · exact h3.symm ▸ (by decide : 3≤5)
  · change (layer G 6).card≤2*(layer G 3).card+2
    omega

private theorem full_val (hc : SixCritical G) {v w : V} (e : G.Adj v w) :
    7≤G.degree w+(row G v).card := by
  have hv := (edge_minimal hc).vizing_adjacency hc.degree_le_six e
  have hs : (G.neighborFinset v).filter (fun z => G.degree z=6 ∧ z≠w)⊆row G v :=
    fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩
  have hle := card_le_card hs
  omega

theorem all_loose_one_pure_closed (hc : SixCritical G)
    (h2 : (layer G 2).card=0) (h3 : (layer G 3).card=1) (h4 : (layer G 4).card=0)
    (hb : 2*edgeCount G-5*vertexCount (V:=V)≤2) : False := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(layer G 3).card by omega)
  have ha3 := (mem_filter.mp ha).2
  have hrow := full_neighbours_two hc a
  obtain ⟨q,hq⟩ := card_pos.mp (show 0<(row G a).card by change 0<((G.neighborFinset a).filter _).card; omega)
  have hq6 := (mem_filter.mp hq).2
  have e := (G.mem_neighborFinset a q).1 (mem_filter.mp hq).1
  have hv := full_val hc e.symm
  have hs : row G q⊆(layer G 6).erase q := by
    intro w hw
    exact mem_erase.mpr ⟨((G.mem_neighborFinset q w).1 (mem_filter.mp hw).1).ne.symm,
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩⟩
  have hle := card_le_card hs
  rw [card_erase_of_mem (show q∈layer G 6 from mem_filter.mpr ⟨mem_univ _,hq6⟩)] at hle
  have hqbound := bad_density_full_bound hc h2 hb
  omega

/-- The (1,1) residual from the prior physical closure, now connected
to actual SixCritical with only light dependencies. -/
theorem all_loose_one_one_closed (hc : SixCritical G)
    (h2 : (layer G 2).card=0) (hT : (tightCubics G).card=0)
    (h3 : (layer G 3).card=1) (h4 : (layer G 4).card=1)
    (hb : 2*edgeCount G-5*vertexCount (V:=V)≤2) : False := by
  classical
  obtain ⟨x,hx⟩ := card_eq_one.mp h3
  obtain ⟨a,ha⟩ := card_eq_one.mp h4
  have dx : G.degree x=3 := (mem_filter.mp (show x∈layer G 3 by rw [hx];simp)).2
  have da : G.degree a=4 := (mem_filter.mp (show a∈layer G 4 by rw [ha];simp)).2
  have hqbound := bad_density_full_bound hc h2 hb
  have hX : (row G x).card=3 := all_loose_row hc hT x dx
  have hcount (v : V) : Main7A2.Lean1SmallEight.count G (layer G 6) v=(row G v).card := by
    unfold Main7A2.Lean1SmallEight.count
    congr 1
    ext w
    simp [layer,row,SimpleGraph.mem_neighborFinset,and_comm]
  apply hc.no_six_colour
  apply Main7A2.Lean1SmallEight.one_one_colourable G x a hx ha
    (min_three_of_zero_two hc h2) hc.degree_le_six (by omega) hX
  · intro q hq
    rw [hcount]
    have e := (G.mem_neighborFinset x q).1 (mem_filter.mp hq).1
    have h := full_val hc e.symm
    omega
  · intro v hv
    rw [hcount]
    by_cases e : G.Adj v a
    · have h := full_val hc e
      simp only [e,ite_true]
      omega
    · have h : 2≤(row G v).card := full_neighbours_two hc v
      simpa [e] using h
  · obtain ⟨p,q,hpq,hp,hq,hp1,hq1⟩ := loose_cubic_private_pair hc dx hX
    have hax : a≠x := by intro h; rw [h,dx] at da; omega
    have hnot (w : V) (hw : w∈row G x) (h1 : (owners G w).card=1) : ¬G.Adj a w := by
      intro e
      have hxO : x∈owners G w := owner_mem.mpr
        ⟨((G.mem_neighborFinset x w).1 (mem_filter.mp hw).1).symm,Or.inl dx⟩
      have haO : a∈owners G w := owner_mem.mpr ⟨e.symm,Or.inr da⟩
      exact hax (card_le_one.mp h1.le a haO x hxO)
    exact ⟨p,q,hpq,hp,hq,hnot p hp hp1,hnot q hq hq1⟩

/-- Remaining small mixed cases are exposed exactly, not hidden
inside a global density assumption. -/
theorem all_loose_reduced_to_mixed (hc : SixCritical G)
    (h2 : (layer G 2).card=0) (hT : (tightCubics G).card=0)
    (h3 : 0<(layer G 3).card)
    (hb : 2*edgeCount G-5*vertexCount (V:=V)≤2) :
    ((layer G 3).card=1 ∧ (layer G 4).card=2) ∨
    ((layer G 3).card=2 ∧ (layer G 4).card=1) := by
  have hcharge := all_loose_charge_bound hc h2 hT hb
  by_cases hfour : (layer G 3).card+(layer G 4).card=4
  · exact False.elim (all_loose_four_low_closed hc h2 hT h3 hfour hb)
  by_cases h10 : (layer G 3).card=1 ∧ (layer G 4).card=0
  · exact False.elim (all_loose_one_pure_closed hc h2 h10.1 h10.2 hb)
  by_cases h11 : (layer G 3).card=1 ∧ (layer G 4).card=1
  · exact False.elim (all_loose_one_one_closed hc h2 hT h11.1 h11.2 hb)
  by_cases h20 : (layer G 3).card=2 ∧ (layer G 4).card=0
  · exact False.elim (Main7A2.Lean1PureTwo.two_cubic_critical_impossible hc h2 h20.1 h20.2 hT hb)
  by_cases h30 : (layer G 3).card=3 ∧ (layer G 4).card=0
  · exact False.elim (all_loose_three_pure_closed hc h2 hT h30.1 h30.2 hb)
  omega

end Main7A2.Lean1R1Physical
#print axioms Main7A2.Lean1R1Physical.all_loose_charge_bound
#print axioms Main7A2.Lean1R1Physical.all_loose_four_low_closed
#print axioms Main7A2.Lean1R1Physical.all_loose_three_pure_closed
#print axioms Main7A2.Lean1R1Physical.all_loose_one_pure_closed
#print axioms Main7A2.Lean1R1Physical.all_loose_one_one_closed
#print axioms Main7A2.Lean1R1Physical.all_loose_reduced_to_mixed
