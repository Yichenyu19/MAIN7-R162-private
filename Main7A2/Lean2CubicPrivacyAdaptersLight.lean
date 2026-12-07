import Main7A2.Lean2EqualityReceiptBoundsLight
import Main7A2.Lean1SmallOneOneClosed
/-! Light adapter for lean1's certified one-one eight-vertex template,
and generic cubic private-pair interface for lean0. Source proof bodies
inherited from R80, CollabTightCubicCapacity and lean1's critical bridge. -/
open Finset Main7
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.Lean2Equality.Physical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A cubic owner with a five-neighbour has genuinely private
full supports, by the general tight-root four-point path theorem. -/
theorem three_with_five_private (hc : SixCritical G) {a b q z : V}
    (ha : G.degree a=3) (hb : G.degree b=5) (e : G.Adj b a)
    (hq : G.degree q=6) (f : G.Adj a q) (g : G.Adj q z)
    (hz : G.degree z≤4) : z=a := by
  by_contra hza
  have hbq : b≠q := by intro h; rw [h,hq] at hb; omega
  have hbz : b≠z := by intro h; rw [← h,hb] at hz; omega
  obtain ⟨φ⟩ := (edge_minimal hc).colour_delete_edge e
  have h := tight_path_full_of_second_nonfull (edge_minimal hc).uncolourable e
    (by omega : G.degree b+G.degree a=6+2) (by omega : G.degree a<6)
    hbq hbz (fun h => hza h.symm) f g.symm φ
  omega


/-- A cubic with only two full neighbours necessarily has a tight five-neighbour.
Consequently both of its full neighbours exclude every other low owner. -/
theorem cubic_two_full_private (hc : SixCritical G) {v : V}
    (hv : G.degree v=3)
    (hrow : ((G.neighborFinset v).filter (fun q => G.degree q=6)).card=2)
    {q z : V} (eqv : G.Adj q v) (hq : G.degree q=6)
    (ez : G.Adj q z) (hz : G.degree z≤4) : z=v := by
  classical
  let N := G.neighborFinset v
  let T := N.filter (fun q => G.degree q=6)
  have hN : N.card=3 := by rw [SimpleGraph.card_neighborFinset_eq_degree,hv]
  change T.card=2 at hrow
  obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card (show T.card<N.card by omega)
  have e := (G.mem_neighborFinset v b).1 hb
  have hb6 : G.degree b≠6 := fun h => hbn (mem_filter.mpr ⟨hb,h⟩)
  have hs := (edge_minimal hc).adj_degree_sum_ge e
  have hb5 : G.degree b=5 := by have := hc.degree_le_six b; omega
  exact three_with_five_private hc hv hb5 e.symm hq eqv.symm ez hz

/-- Cubics with two full neighbours consume private support capacity;
all other cubics have exactly three full neighbours. -/
theorem cubic_full_row_dichotomy (hc : SixCritical G) {v : V}
    (hv : G.degree v=3) :
    ((G.neighborFinset v).filter (fun q => G.degree q=6)).card=2 ∨
    ((G.neighborFinset v).filter (fun q => G.degree q=6)).card=3 := by
  have hl := full_neighbours_two hc v
  have hu := card_le_card (filter_subset (fun q => G.degree q=6) (G.neighborFinset v))
  rw [SimpleGraph.card_neighborFinset_eq_degree,hv] at hu
  omega



theorem six_cubic_private_pair (hc : SixCritical G) {a : V}
    (ha : G.degree a=3) :
    ∃ p q : V, p≠q ∧ G.Adj a p ∧ G.Adj a q ∧
      G.degree p=6 ∧ G.degree q=6 ∧
      (∀ z, G.degree z≤4 → G.Adj p z → z=a) ∧
      (∀ z, G.degree z≤4 → G.Adj q z → z=a) := by
  classical
  rcases cubic_full_row_dichotomy hc ha with h2|h3
  · obtain ⟨p,q,hpq,hF⟩ := card_eq_two.mp h2
    have hp : p∈fullRow G a := by change p∈fullRow G a; rw [show fullRow G a={p,q} from hF]; simp
    have hq : q∈fullRow G a := by change q∈fullRow G a; rw [show fullRow G a={p,q} from hF]; simp
    have ep := (G.mem_neighborFinset a p).1 (mem_filter.mp hp).1
    have eq := (G.mem_neighborFinset a q).1 (mem_filter.mp hq).1
    have dp := (mem_filter.mp hp).2
    have dq := (mem_filter.mp hq).2
    exact ⟨p,q,hpq,ep,eq,dp,dq,
      fun z hz e => cubic_two_full_private hc ha h2 ep.symm dp e hz,
      fun z hz e => cubic_two_full_private hc ha h2 eq.symm dq e hz⟩
  · exact loose_cubic_private_pair hc ha h3

open Main7A2.Lean1SmallEight (count one_one_colourable)
open Main7A2.Lean1R1Physical (row)
/-- The one-cubic, one-quartic all-loose density case, with no
additional local hypotheses. -/
theorem one_one_critical_impossible (hc : SixCritical G)
    (h2 : (layer G 2).card=0)
    (h3 : (layer G 3).card=1)
    (h4 : (layer G 4).card=1)
    (hT : (tightCubics G).card=0)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2) : False := by
  classical
  obtain ⟨x,hx⟩ := card_eq_one.mp h3
  obtain ⟨a,ha⟩ := card_eq_one.mp h4
  have dx := (mem_layer G x 3).1 (show x∈layer G 3 by rw [hx];simp)
  have da := (mem_layer G a 4).1 (show a∈layer G 4 by rw [ha];simp)
  have hmin (v : V) : 3≤G.degree v := by
    have hm := min_degree_two hc v
    by_contra hn
    have hd : G.degree v=2 := by omega
    have hpos := card_pos.mpr ⟨v,(mem_layer G v 2).2 hd⟩
    omega
  have hQ : (layer G 6).card≤5 := by
    have h := excess_layers hc
    rw [h2,h3,h4] at h
    change (layer G 6).card≤5
    omega
  have hrow : (row G x).card=3 := by
    exact all_loose_row hc hT x dx
  have hcount (v : V) : count G (Main7A2.Lean1R1Physical.layer G 6) v=(row G v).card := by
    unfold count
    congr 1
    ext w
    simp [Main7A2.Lean1R1Physical.layer,row,SimpleGraph.mem_neighborFinset,and_comm]
  have hval {v w : V} (e : G.Adj v w) : 7≤G.degree w+count G (Main7A2.Lean1R1Physical.layer G 6) v := by
    have hv := (edge_minimal hc).vizing_adjacency hc.degree_le_six e
    have hs : (G.neighborFinset v).filter (fun z => G.degree z=6 ∧ z≠w)⊆row G v :=
      fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩
    have hle := card_le_card hs
    rw [hcount]
    omega
  apply hc.no_six_colour
  apply one_one_colourable G x a hx ha hmin hc.degree_le_six hQ hrow
  · intro q hq
    have e := (G.mem_neighborFinset x q).1 (mem_filter.mp hq).1
    have h := hval e.symm
    omega
  · intro v hv
    by_cases e : G.Adj v a
    · have h := hval e
      simp only [e,ite_true]
      omega
    · have h := full_neighbours_two hc v
      rw [hcount]
      simpa [e,row] using h
  · obtain ⟨p,q,hpq,ep,eq,dp,dq,hp,hq⟩ := loose_cubic_private_pair hc dx hrow
    have hax : a≠x := by intro h; rw [h,dx] at da; omega
    exact ⟨p,q,hpq,mem_filter.mpr ⟨(G.mem_neighborFinset x p).2 ep,dp⟩,
      mem_filter.mpr ⟨(G.mem_neighborFinset x q).2 eq,dq⟩,
      fun e => hax (hp a (by omega) e.symm),
      fun e => hax (hq a (by omega) e.symm)⟩

end Main7A2.Lean2Equality.Physical
#print axioms Main7A2.Lean2Equality.Physical.six_cubic_private_pair
#print axioms Main7A2.Lean2Equality.Physical.one_one_critical_impossible
