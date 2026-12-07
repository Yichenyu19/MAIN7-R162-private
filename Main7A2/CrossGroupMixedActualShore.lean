import Main7A2.CrossGroupMixedPairExpansion
import Main7.FanAdjacency

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.CrossGroupMixed
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- VAL on the actual full shore, before and after one deletion. -/
theorem full_shore_val (hc : SevenCritical G) {q a : V} (e : G.Adj q a) :
    8≤G.degree a+((univ.filter (fun v : V => G.degree v=7)).filter (G.Adj q)).card := by
  have h := hc.vizing_adjacency e
  have hs : (G.neighborFinset q).filter (fun v => G.degree v=7 ∧ v≠a) ⊆
      (univ.filter (fun v : V => G.degree v=7)).filter (G.Adj q) := by
    intro v hv
    obtain ⟨hv,hv7,_⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hv7⟩,
      (G.mem_neighborFinset q v).1 hv⟩
  exact h.trans (Nat.add_le_add_left (card_le_card hs) _)

/-- If the original shore has at least four internal neighbours,
removing at most one row preserves the needed degree three. -/
theorem full_shore_degree_after_delete (Q R : Finset V)
    (hR : R⊆Q) (hd : Q.card≤R.card+1)
    (hdeg : ∀ q∈R, 4≤(Q.filter (G.Adj q)).card) :
    ∀ q∈R, 3≤(R.filter (G.Adj q)).card := by
  intro q hq
  have hsub : R.filter (G.Adj q)⊆Q.filter (G.Adj q) :=
    filter_subset_filter _ hR
  have hs : (Q.filter (G.Adj q)) \ (R.filter (G.Adj q))⊆Q\R := by
    intro v hv
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨(mem_filter.mp h1).1,
      fun h => h2 (mem_filter.mpr ⟨h,(mem_filter.mp h1).2⟩)⟩
  have h1 := card_sdiff_add_card_eq_card hsub
  have h2 := card_sdiff_add_card_eq_card hR
  have h3 := card_le_card hs
  have h4 := hdeg q hq
  omega

/-- The actual retained neighbour rows follow from the original full
neighbourhoods, and no longer need independent Hall expansion hypotheses. -/
theorem actual_full_high_shore_matching (hc : SevenCritical G)
    (L R : Finset V) (x : ↥L) (k : ℕ) (hk : k=2 ∨ k=3)
    (hL : L.card=k+1) (hx : G.degree x=5)
    (hfour : ∀ a : ↥L, a≠x → G.degree a=4)
    (hfull : ∀ a : ↥L, ∀ q, G.Adj a q → G.degree q=7)
    (hQ : (univ.filter (fun v : V => G.degree v=7)).card=2*k+3)
    (hR : R⊆univ.filter (fun v : V => G.degree v=7))
    (hRcard : R.card=k+5)
    (hcap : ∀ q∈(univ.filter (fun v : V => G.degree v=7)),
      (univ.filter (fun a : ↥L => G.Adj a q)).card≤2)
    (hbudget : ∀ a : ↥L, a≠x →
      ((G.neighborFinset a)∩((univ.erase x).erase a).biUnion
        (fun b : ↥L => G.neighborFinset b)).card≤2)
    (hquartic : k=3 → ∀ q∈R, ∃ a : ↥L, a≠x ∧ G.Adj a q) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts=(↑(L∪R) : Set V) := by
  classical
  let Q := univ.filter (fun v : V => G.degree v=7)
  let N (a : ↥L) := Q.filter (G.Adj a)
  have hW : Fintype.card ↥L=k+1 := by simpa using hL
  have hN (a : ↥L) : N a=G.neighborFinset a := by
    ext q
    simp only [N,Q,mem_filter,mem_univ,true_and,SimpleGraph.mem_neighborFinset]
    exact ⟨And.right,fun e => ⟨hfull a q e,e⟩⟩
  have hNx : (N x).card=5 := by rw [hN,SimpleGraph.card_neighborFinset_eq_degree,hx]
  have hNa (a : ↥L) (ha : a≠x) : (N a).card=4 := by
    rw [hN,SimpleGraph.card_neighborFinset_eq_degree,hfour a ha]
  have hs (a : ↥L) : N a⊆Q := filter_subset _ _
  have hC (q : V) (hq : q∈Q) :
      (univ.filter (fun a : ↥L => q∈N a)).card≤2 := by
    have hsub : univ.filter (fun a : ↥L => q∈N a)⊆
        univ.filter (fun a : ↥L => G.Adj a q) := by
      intro a ha
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp ha).2).2⟩
    exact (card_le_card hsub).trans (hcap q hq)
  have hB (a : ↥L) (ha : a≠x) :
      (N a∩((univ.erase x).erase a).biUnion N).card≤2 := by
    have he : N = fun b : ↥L => G.neighborFinset b := funext hN
    rw [he]
    exact hbudget a ha
  have hpair := full_high_pair_expansion Q N x k hk hW hQ hNx hNa hs hC hB
  have hmin (a : ↥L) : 4≤(N a).card := by
    by_cases ha : a=x
    · rw [ha,hNx]; decide
    · rw [hNa a ha]
  have hsum : (∑ a : ↥L,(N a).card)=4*k+5 := by
    have he : (univ.erase x : Finset ↥L).card=k := by
      rw [card_erase_of_mem (mem_univ x),card_univ,hW]
      omega
    have h1 : (∑ a∈univ.erase x,(N a).card)=4*k := by
      calc
        _ = ∑ a∈univ.erase x,(4:ℕ) := sum_congr rfl (fun a ha => hNa a (mem_erase.mp ha).1)
        _ = _ := by rw [sum_const,nsmul_eq_mul,he]; exact Nat.mul_comm _ _
    have h2 := sum_erase_add (s:=univ) (f:=fun a : ↥L => (N a).card) (mem_univ x)
    rw [h1,hNx] at h2
    exact h2.symm
  have ht : 2*Q.card≤(∑ a : ↥L,(N a).card)+1 := by
    rw [hsum]
    change Q.card=2*k+3 at hQ
    omega
  obtain ⟨hm,hlarge⟩ := full_high_expansion Q R N k hk hW hQ hR hRcard hs hmin hC ht hpair
  have hrow (a : ↥L) : N a∩R=R.filter (G.Adj a) := by
    ext q
    simp only [N,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hR h.1,h.2⟩,h.1⟩⟩
  have hdis : Disjoint L R := by
    apply disjoint_left.mpr
    intro v hv hvr
    have h7 := (mem_filter.mp (hR hvr)).2
    let a : ↥L := ⟨v,hv⟩
    by_cases ha : a=x
    · have h := hx
      rw [← ha] at h
      change G.degree v=5 at h
      omega
    · have h := hfour a ha
      change G.degree v=4 at h
      omega
  have hdeg : ∀ q∈R, 3≤(R.filter (G.Adj q)).card := by
    rcases hk with hk2|hk3
    · have hEq : R=Q := eq_of_subset_of_card_le hR (by omega)
      intro q hq
      have hcover := (full_high_column_budget Q N hs hC ht univ).1 rfl
      have hqQ : q∈Q := hR hq
      rw [← hcover] at hqQ
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp hqQ
      have e := (mem_filter.mp ha).2.symm
      have hv := full_shore_val hc e
      change 8≤G.degree a+(Q.filter (G.Adj q)).card at hv
      have hda : G.degree a≤5 := by
        by_cases h : a=x
        · rw [h,hx]
        · rw [hfour a h]; decide
      rw [hEq]
      omega
    · apply full_shore_degree_after_delete Q R hR (by omega)
      intro q hq
      obtain ⟨a,ha,e⟩ := hquartic hk3 q hq
      have hv := full_shore_val hc e.symm
      change 8≤G.degree a+(Q.filter (G.Adj q)).card at hv
      rw [hfour a ha] at hv
      omega
  exact full_high_shore_matching_of_min_degree hdis (by omega) (by omega) hdeg
    (fun a => by rw [← hrow]; exact hm a)
    (fun X hX => by simpa only [hrow] using hlarge X hX)
end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.full_shore_val
#print axioms Main7A2.CrossGroupMixed.full_shore_degree_after_delete
#print axioms Main7A2.CrossGroupMixed.actual_full_high_shore_matching
