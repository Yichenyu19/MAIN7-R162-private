import Main7A2.Lean1R1PhysicalConservation
import Main7A2.Lean1SmallEightCertificate
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
open Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.Lean1SmallEight
open Main7 Main7A2.Lean1R1Physical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def count (S : Finset V) (v : V) := (S.filter (G.Adj v)).card
def cut (S T : Finset V) := ∑ v∈S, count G T v
theorem count_eq_sum (S : Finset V) (v : V) :
    count G S v = ∑ w∈S, if G.Adj v w then (1:Nat) else 0 := by
  rw [←sum_filter]
  simp [count]
theorem cut_symm (S T : Finset V) : cut G S T = cut G T S := by
  unfold cut
  simp only [count_eq_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  simp [SimpleGraph.adj_comm]
theorem count_disjoint (S T : Finset V) (h : Disjoint S T) (v : V) :
    count G (S∪T) v=count G S v+count G T v := by
  simp only [count_eq_sum]
  exact sum_union h
theorem count_univ (v : V) : count G univ v=G.degree v := by
  unfold count
  rw [←G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

/-- One cubic and one quartic in the bad-density region.
Local critical-graph consequences are stated explicitly to allow an
independent lightweight proof; no small-order premise is used. -/
theorem one_one_order_eight
    (x a : V) (hx : layer G 3={x}) (ha : layer G 4={a})
    (hmin : ∀ v, 3≤G.degree v) (hmax : ∀ v, G.degree v≤6)
    (hQ : (layer G 6).card≤5)
    (hloose : (row G x).card=3)
    (hval : ∀ q∈row G x, 4≤count G (layer G 6) q)
    (hfive : ∀ v∈layer G 5, 2+(if G.Adj v a then 1 else 0)≤count G (layer G 6) v)
    (hpriv : ∃ p q : V, p≠q ∧ p∈row G x ∧ q∈row G x ∧ ¬G.Adj a p ∧ ¬G.Adj a q) :
    (layer G 6).card=5 ∧ (layer G 5).card=1 ∧ (row G a).card=3 := by
  classical
  let Q := layer G 6
  let B := layer G 5
  let R := row G x
  have dx : G.degree x=3 := (mem_filter.mp (show x∈layer G 3 by rw [hx];simp)).2
  have da : G.degree a=4 := (mem_filter.mp (show a∈layer G 4 by rw [ha];simp)).2
  have hxa : x≠a := by intro h; rw [h] at dx; omega
  have hR : R⊆Q := fun q hq => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hq).2⟩
  have hrow : R=G.neighborFinset x := eq_of_subset_of_card_le (filter_subset _ _) (by
    rw [G.card_neighborFinset_eq_degree,dx]; exact hloose.ge)
  have hxfull (v : V) (e : G.Adj x v) : G.degree v=6 :=
    (mem_filter.mp (show v∈R by rw [hrow]; exact (G.mem_neighborFinset x v).2 e)).2
  have hQa : Q.card=5 := by
    obtain ⟨q,hq⟩ := card_pos.mp (show 0<R.card by change 0<(row G x).card; omega)
    have hsub : Q.filter (G.Adj q)⊆Q.erase q := by
      intro v hv
      exact mem_erase.mpr ⟨(mem_filter.mp hv).2.ne.symm,(mem_filter.mp hv).1⟩
    have h := card_le_card hsub
    rw [card_erase_of_mem (hR hq)] at h
    have hv := hval q hq
    change 4≤(Q.filter (G.Adj q)).card at hv
    change Q.card≤5 at hQ
    omega
  have hjoin (q : V) (hq : q∈R) (w : V) (hw : w∈Q) (hne : q≠w) : G.Adj q w := by
    have hs : Q.filter (G.Adj q)⊆Q.erase q := by
      intro v hv
      exact mem_erase.mpr ⟨(mem_filter.mp hv).2.ne.symm,(mem_filter.mp hv).1⟩
    have he := eq_of_subset_of_card_le hs (by
      rw [card_erase_of_mem (hR hq),hQa]
      exact hval q hq)
    have hm : w∈Q.erase q := mem_erase.mpr ⟨hne.symm,hw⟩
    rw [←he] at hm
    exact (mem_filter.mp hm).2
  have hQQ : 18≤cut G Q Q := by
    have hrest (q : V) (hq : q∈Q\R) : 3≤count G Q q := by
      have hs : R⊆Q.filter (G.Adj q) := by
        intro w hw
        exact mem_filter.mpr ⟨hR hw,(hjoin w hw q (mem_sdiff.mp hq).1
          (fun h => (mem_sdiff.mp hq).2 (h ▸ hw))).symm⟩
      have h := card_le_card hs
      change R.card=3 at hloose
      exact hloose ▸ h
    have hsum1 : 4*R.card≤∑ q∈R,count G Q q := by
      simpa [mul_comm] using (sum_le_sum (s:=R) (fun q hq => hval q hq))
    have hsum2 : 3*(Q\R).card≤∑ q∈Q\R,count G Q q := by
      simpa [mul_comm] using (sum_le_sum (s:=Q\R) hrest)
    have hpart := card_sdiff_add_card_eq_card hR
    have he : (Q\R)∪R=Q := sdiff_union_of_subset hR
    have hdis : Disjoint (Q\R) R := by
      apply disjoint_left.mpr
      intro v hv hvR
      exact (mem_sdiff.mp hv).2 hvR
    have hsum := sum_union (f:=count G Q) hdis
    rw [he] at hsum
    unfold cut
    change R.card=3 at hloose
    omega
  have hd34 : Disjoint (layer G 3) (layer G 4) := by
    rw [hx,ha]
    simp [hxa]
  have hdis (i j : Nat) (hne : i≠j) : Disjoint (layer G i) (layer G j) := by
    apply disjoint_left.mpr
    intro v hi hj
    exact hne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have hdB : Disjoint (layer G 3∪layer G 4) B :=
    disjoint_union_left.mpr ⟨hdis 3 5 (by decide),hdis 4 5 (by decide)⟩
  have hdQ : Disjoint ((layer G 3∪layer G 4)∪B) Q :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdis 3 6 (by decide),hdis 4 6 (by decide)⟩,hdis 5 6 (by decide)⟩
  have huniv : ((layer G 3∪layer G 4)∪B)∪Q=univ := by
    ext v
    simp only [mem_union,mem_univ,iff_true]
    have h1 := hmin v
    have h2 := hmax v
    have h : G.degree v=3 ∨ G.degree v=4 ∨ G.degree v=5 ∨ G.degree v=6 := by omega
    simpa [layer,or_assoc,B,Q] using h
  have hparts (v : V) : count G (layer G 3) v+count G (layer G 4) v+
      count G B v+count G Q v=G.degree v := by
    rw [←count_disjoint G _ _ hd34,←count_disjoint G _ _ hdB,
      ←count_disjoint G _ _ hdQ,huniv,count_univ]
  have hcnt : count G Q x=3 := by
    have he : Q.filter (G.Adj x)=R := by
      ext w
      simp [Q,R,layer,row,SimpleGraph.mem_neighborFinset,and_comm]
    unfold count
    rw [he]
    exact hloose
  have hk : count G Q a=(row G a).card := by
    unfold count
    congr 1
    ext w
    simp [Q,layer,row,SimpleGraph.mem_neighborFinset,and_comm]
  have hkB : count G B a+count G Q a=4 := by
    have hn : ¬ G.Adj a x := fun e => by have h := hxfull a e.symm; omega
    have h := hparts a
    have h0 : count G (layer G 3) a=0 := by simp [count,hx,hn]
    have h1 : count G (layer G 4) a=0 := by simp [count,ha]
    omega
  have hsQ : cut G Q (layer G 3)+cut G Q (layer G 4)+cut G Q B+cut G Q Q=6*Q.card := by
    unfold cut
    rw [←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
    calc
      _ = ∑ q∈Q,(6:Nat) := sum_congr rfl (fun q hq => by
        rw [hparts]; exact (mem_filter.mp hq).2)
      _ = _ := by simp [mul_comm]
  have hc3 : cut G Q (layer G 3)=3 := by
    rw [cut_symm]
    simp [cut,hx,hcnt]
  have hc4 : cut G Q (layer G 4)=count G Q a := by
    rw [cut_symm]
    simp [cut,ha]
  have hcut : 2*B.card+count G B a≤cut G Q B := by
    have h := sum_le_sum (s:=B) hfive
    rw [sum_add_distrib] at h
    have he : (∑ v∈B, if G.Adj v a then (1:Nat) else 0)=count G B a := by
      rw [count_eq_sum]
      apply sum_congr rfl
      intro v _
      simp [SimpleGraph.adj_comm]
    rw [he] at h
    rw [cut_symm G Q B]
    unfold cut
    simpa [mul_comm] using h
  have hBmax : B.card≤2 := by omega
  have hsumdeg : (∑ v : V, G.degree v)=3+4+5*B.card+6*Q.card := by
    rw [←huniv,sum_union hdQ,sum_union hdB,sum_union hd34,hx,ha]
    simp only [sum_singleton,dx,da]
    have hb : (∑ v∈B,G.degree v)=∑ _v∈B,(5:Nat) :=
      sum_congr rfl (fun v hv => (mem_filter.mp hv).2)
    have hq : (∑ v∈Q,G.degree v)=∑ _v∈Q,(6:Nat) :=
      sum_congr rfl (fun v hv => (mem_filter.mp hv).2)
    rw [hb,hq]
    simp [mul_comm]
  have hp := G.sum_degrees_eq_twice_card_edges
  rw [hsumdeg] at hp
  have hB : B.card=1 := by omega
  obtain ⟨p,q,hpq,hpR,hqR,hpa,hqa⟩ := hpriv
  have hs : ({p,q}:Finset V)⊆Q := by
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact hR hpR
    · rw [mem_singleton] at hv
      subst v
      exact hR hqR
  have hsub : Q.filter (G.Adj a)⊆Q\({p,q}:Finset V) := by
    intro v hv
    refine mem_sdiff.mpr ⟨(mem_filter.mp hv).1,?_⟩
    intro hm
    rcases mem_insert.mp hm with rfl|hm
    · exact hpa (mem_filter.mp hv).2
    · rw [mem_singleton] at hm
      subst v
      exact hqa (mem_filter.mp hv).2
  have hcap := card_le_card hsub
  rw [card_sdiff_of_subset hs,card_pair hpq,hQa] at hcap
  have hba : count G B a≤B.card := card_le_card (filter_subset _ _)
  change count G Q a≤5-2 at hcap
  exact ⟨hQa,hB,by omega⟩
end Main7A2.Lean1SmallEight
#print axioms Main7A2.Lean1SmallEight.one_one_order_eight
