import Main7A2.Lean1SmallOneOneReduction
import Main7A2.Lean2EqualityCubicShaveLight
import Mathlib.Tactic.FinCases

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
set_option linter.unnecessarySimpa false
namespace Main7A2.Lean1PureTwo
open Main7A2.Lean1R1Physical
open Main7A2.Lean1SmallEight (count cut count_eq_sum cut_symm count_disjoint count_univ)
open Main7A2.Lean2Equality.Physical (edge_minimal lean1_shared_no_triangle)
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem memL (v : V) (d : Nat) : v∈layer G d ↔ G.degree v=d := by simp [layer]
private theorem row_mem {a q : V} : q∈row G a ↔ G.Adj a q ∧ G.degree q=6 := by simp [row]
private theorem row_sub (a : V) : row G a⊆layer G 6 :=
  fun q hq => (memL q 6).2 (row_mem.mp hq).2
private theorem row_count (v : V) : count G (layer G 6) v=(row G v).card := by
  unfold count
  congr 1
  ext w
  simp [layer,row,SimpleGraph.mem_neighborFinset,and_comm]
private theorem full_val (hc : SixCritical G) {v w : V} (e : G.Adj v w) :
    7≤G.degree w+(row G v).card := by
  have hv := (edge_minimal hc).vizing_adjacency hc.degree_le_six e
  have hs : (G.neighborFinset v).filter (fun z => G.degree z=6 ∧ z≠w)⊆row G v :=
    fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩
  have hle := card_le_card hs
  omega

/-- In the two-cubic bad-density range, their three-support rows
are disjoint. A shared centre has four full neighbours avoiding
both cubic rows, which already needs at least seven full vertices. -/
theorem two_cubic_disjoint (hc : SixCritical G)
    {x z : V} (hx : G.degree x=3) (hz : G.degree z=3) (hxz : x≠z)
    (hX : (row G x).card=3) (hQ : (layer G 6).card≤6) :
    Disjoint (row G x) (row G z) := by
  apply disjoint_left.mpr
  intro y hyX hyZ
  have ⟨ex,dy⟩ := row_mem.mp hyX
  have ez := (row_mem.mp hyZ).1
  let R := row G y
  have hR : 4≤R.card := by
    have h := full_val hc ex.symm
    change 4≤(row G y).card
    omega
  have hd : Disjoint R (row G x) := by
    apply disjoint_left.mpr
    intro w hw hXw
    exact lean1_shared_no_triangle hc hz dy hx (row_mem.mp hw).2 hxz.symm
      ez ex.symm (row_mem.mp hw).1 (row_mem.mp hXw).1
  have hs : R∪row G x⊆layer G 6 := union_subset (row_sub y) (row_sub x)
  have h := card_le_card hs
  rw [card_union_of_disjoint hd] at h
  omega

/-- Light physical population reduction, not a numerical search. -/
theorem two_cubic_population (hc : SixCritical G)
    {x z : V} (hxz : x≠z) (hD : layer G 3={x,z})
    (hmin : ∀ v, 3≤G.degree v) (h4 : (layer G 4).card=0)
    (hX : (row G x).card=3) (hZ : (row G z).card=3)
    (hQ : (layer G 6).card≤6)
    (hfive : ∀ v∈layer G 5, 2≤(row G v).card) :
    (layer G 6).card=6 ∧ (layer G 5).card=0 ∧
      Disjoint (row G x) (row G z) ∧ row G x∪row G z=layer G 6 := by
  classical
  let D := layer G 3
  let B := layer G 5
  let Q := layer G 6
  let X := row G x
  let Z := row G z
  have dx := (memL x 3).1 (show x∈layer G 3 by rw [hD]; simp)
  have dz := (memL z 3).1 (show z∈layer G 3 by rw [hD]; simp)
  have hdis := two_cubic_disjoint hc dx dz hxz hX hQ
  have hsub := union_subset (row_sub (G:=G) x) (row_sub (G:=G) z)
  have hpop := card_le_card hsub
  rw [card_union_of_disjoint hdis,hX,hZ] at hpop
  have hQ6 : Q.card=6 := by change (layer G 6).card=6; omega
  have hcover : X∪Z=Q := eq_of_subset_of_card_le hsub (by
    rw [card_union_of_disjoint hdis,hX,hZ]; exact hQ6.le)
  have hrowX : X=G.neighborFinset x := eq_of_subset_of_card_le (filter_subset _ _) (by
    rw [G.card_neighborFinset_eq_degree,dx]; exact hX.ge)
  have hrowZ : Z=G.neighborFinset z := eq_of_subset_of_card_le (filter_subset _ _) (by
    rw [G.card_neighborFinset_eq_degree,dz]; exact hZ.ge)
  have hno (v : V) (hv : G.degree v≠6) : ¬G.Adj v x ∧ ¬G.Adj v z := by
    constructor
    · intro e
      have hm : v∈X := hrowX ▸ (G.mem_neighborFinset x v).2 e.symm
      exact hv (row_mem.mp hm).2
    · intro e
      have hm : v∈Z := hrowZ ▸ (G.mem_neighborFinset z v).2 e.symm
      exact hv (row_mem.mp hm).2
  have hdiff (i j : Nat) (hne : i≠j) : Disjoint (layer G i) (layer G j) := by
    apply disjoint_left.mpr
    intro v hi hj
    exact hne (((memL v i).1 hi).symm.trans ((memL v j).1 hj))
  have hdB : Disjoint D B := hdiff 3 5 (by decide)
  have hdQ : Disjoint (D∪B) Q :=
    disjoint_union_left.mpr ⟨hdiff 3 6 (by decide),hdiff 5 6 (by decide)⟩
  have huniv : D∪B∪Q=univ := by
    ext v
    simp only [mem_union,mem_univ,iff_true]
    have h1 := hmin v
    have h2 := hc.degree_le_six v
    have hnot : G.degree v≠4 := by
      intro e
      have hp := card_pos.mpr ⟨v,(memL v 4).2 e⟩
      omega
    have h : G.degree v=3 ∨ G.degree v=5 ∨ G.degree v=6 := by omega
    simpa [D,B,Q,layer,or_assoc] using h
  have hparts (v : V) : count G D v+count G B v+count G Q v=G.degree v := by
    rw [←count_disjoint G D B hdB,←count_disjoint G _ _ hdQ,huniv,count_univ]
  have hfull (q : V) (hq : q∈Q) : 4≤count G Q q := by
    have hm : q∈X∪Z := hcover ▸ hq
    rw [row_count]
    rcases mem_union.mp hm with hm|hm
    · have h := full_val hc (row_mem.mp hm).1.symm
      omega
    · have h := full_val hc (row_mem.mp hm).1.symm
      omega
  have howner (q : V) (hq : q∈Q) : 1≤count G D q := by
    have hm : q∈X∪Z := hcover ▸ hq
    apply card_pos.mpr
    rcases mem_union.mp hm with hm|hm
    · exact ⟨x,mem_filter.mpr ⟨(memL x 3).2 dx,(row_mem.mp hm).1.symm⟩⟩
    · exact ⟨z,mem_filter.mpr ⟨(memL z 3).2 dz,(row_mem.mp hm).1.symm⟩⟩
  have hqfive (q : V) (hq : q∈Q) : count G B q≤1 := by
    have h := hparts q
    have h1 := hfull q hq
    have h2 := howner q hq
    have hd := (memL q 6).1 hq
    omega
  have hcut : cut G B Q≤6 := by
    rw [cut_symm]
    unfold cut
    calc
      _ ≤ ∑ _q∈Q,(1:Nat) := sum_le_sum hqfive
      _ = 6 := by simp [hQ6]
  have hBbound : 2*B.card≤cut G B Q := by
    have hp (v : V) (hv : v∈B) : 2≤count G Q v := by
      rw [row_count]; exact hfive v hv
    unfold cut
    simpa [mul_comm] using (sum_le_sum (s:=B) hp)
  have hB3 : B.card≤3 := by omega
  have hBzero (v : V) (hv : v∈B) : count G D v=0 := by
    have h := hno v (by have := (memL v 5).1 hv; omega)
    simp [count,D,hD,h.1,h.2]
  have hBinternal (v : V) (hv : v∈B) : count G B v≤B.card-1 := by
    have hs : B.filter (G.Adj v)⊆B.erase v := by
      intro w hw
      exact mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm,(mem_filter.mp hw).1⟩
    have h := card_le_card hs
    rw [card_erase_of_mem hv] at h
    exact h
  have hBfull3 (v : V) (hv : v∈B) : 3≤count G Q v := by
    have hp := hparts v
    have hd := (memL v 5).1 hv
    have h0 := hBzero v hv
    have hi := hBinternal v hv
    omega
  have hBcut3 : 3*B.card≤cut G B Q := by
    unfold cut
    simpa [mul_comm] using (sum_le_sum (s:=B) hBfull3)
  have hB2 : B.card≤2 := by omega
  have hBfull4 (v : V) (hv : v∈B) : 4≤count G Q v := by
    have hp := hparts v
    have hd := (memL v 5).1 hv
    have h0 := hBzero v hv
    have hi := hBinternal v hv
    omega
  have hBcut4 : 4*B.card≤cut G B Q := by
    unfold cut
    simpa [mul_comm] using (sum_le_sum (s:=B) hBfull4)
  have hsumdeg : (∑ v : V,G.degree v)=6+5*B.card+6*Q.card := by
    rw [←huniv,sum_union hdQ,sum_union hdB]
    have hDsum : (∑ v∈D,G.degree v)=6 := by
      change (∑ v∈layer G 3,G.degree v)=6
      rw [hD,sum_pair hxz,dx,dz]
    have hb : (∑ v∈B,G.degree v)=∑ _v∈B,(5:Nat) :=
      sum_congr rfl (fun v hv => (memL v 5).1 hv)
    have hq : (∑ v∈Q,G.degree v)=∑ _v∈Q,(6:Nat) :=
      sum_congr rfl (fun v hv => (memL v 6).1 hv)
    rw [hDsum,hb,hq]
    simp [mul_comm]
  have hp := G.sum_degrees_eq_twice_card_edges
  rw [hsumdeg] at hp
  have hB0 : B.card=0 := by omega
  exact ⟨hQ6,hB0,hdis,hcover⟩

end Main7A2.Lean1PureTwo
#print axioms Main7A2.Lean1PureTwo.two_cubic_disjoint
#print axioms Main7A2.Lean1PureTwo.two_cubic_population
