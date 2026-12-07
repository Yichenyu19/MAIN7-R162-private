import Main7.FanAdjacency
import Main7.RootedColourShave
import Mathlib.Combinatorics.SimpleGraph.Matching

open Main7 Finset Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Lean0R152
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In a 13-vertex 7-critical graph of 40 edges, every quartic
can be exposed by an actual matching covering all other vertices.
Counting missing colours bypasses the sharp local triangle lemma. -/
theorem exposed_quartic_matching (hc : SevenCritical G)
    (hn : Fintype.card V=13) (he : G.edgeFinset.card=40)
    {a : V} (da : G.degree a=4) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts=({a}:Set V)ᶜ := by
  classical
  obtain ⟨b,hb⟩ := card_pos.mp (show 0<(G.neighborFinset a).card by
    rw [SimpleGraph.card_neighborFinset_eq_degree,da]; omega)
  have e := (G.mem_neighborFinset a b).1 hb
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  let m (c : Fin 7) : ℕ := (univ.filter (fun v : V => φ.Missing v c)).card
  let S := φ.retainedMissing univ a
  have hS : S.card=4 := by
    have h := φ.degree_add_fanMissing e a
    rw [da] at h
    simp at h
    change (φ.retainedMissing univ a).card=4
    omega
  have hsum : (∑ c : Fin 7, m c)=13 := by
    have hrow (v : V) : (φ.retainedMissing univ v).card = ∑ c : Fin 7, if φ.Missing v c then 1 else 0 := by
      unfold ProperEdgeColouring.retainedMissing
      rw [← sum_filter]
      simp
    have hcol (c : Fin 7) : m c = ∑ v : V, if φ.Missing v c then 1 else 0 := by
      unfold m
      rw [← sum_filter]
      simp
    have hswap : (∑ c : Fin 7,m c) = ∑ v : V,(φ.retainedMissing univ v).card := by
      simp_rw [hcol,hrow]
      exact sum_comm
    have h := sum_congr (s₁ := (univ:Finset V)) rfl (fun v _ => φ.degree_add_fanMissing e v)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at h
    have hAB : (univ.filter (fun v : V => v=a ∨ v=b)) = {a,b} := by ext v; simp
    rw [← sum_filter,hAB,sum_const,nsmul_eq_mul,card_pair e.ne] at h
    have hhand := G.sum_degrees_eq_twice_card_edges
    rw [he] at hhand
    rw [hn,hhand] at h
    omega
  have hodd (c : Fin 7) : Odd (m c) := by
    let P := (univ:Finset V).filter (fun v => ¬ φ.Missing v c)
    let D := (univ:Finset V).filter (fun v => φ.Missing v c)
    have hP : Even P.card := by
      let J := φ.colourMatching c (G.deleteEdges_le _)
      letI : Fintype J.verts := Fintype.ofFinite _
      have h := (φ.colourMatching_isMatching c (G.deleteEdges_le _)).even_card
      have he : J.verts.toFinset = P := by
        ext v
        simp only [Set.mem_toFinset, P, mem_filter, mem_univ, true_and]
        change (∃ w, ∃ f : (FanRoot G a b).Adj v w, φ.colour f=c) ↔ ¬ φ.Missing v c
        simp only [ProperEdgeColouring.Missing,not_forall,not_not]
      rwa [he] at h
    have hdis : Disjoint P D := disjoint_left.mpr (fun v hp hd =>
      (mem_filter.mp hp).2 (mem_filter.mp hd).2)
    have hu : P∪D=univ := by
      ext v
      by_cases h : φ.Missing v c <;> simp [P,D,h]
    have hcard := congrArg Finset.card hu
    rw [card_union_of_disjoint hdis,card_univ,hn] at hcard
    change P.card + m c=13 at hcard
    obtain ⟨j,hj⟩ := hP
    exact ⟨(m c)/2,by omega⟩
  have hpos (c : Fin 7) : 1≤m c := by obtain ⟨j,hj⟩ := hodd c; omega
  have hgood : ∃ c ∈ S,m c=1 := by
    by_contra hn'
    push_neg at hn'
    have hpoint (c : Fin 7) : 1+(if c∈S then 2 else 0)≤m c := by
      by_cases hcS : c∈S
      · obtain ⟨j,hj⟩ := hodd c
        have hne := hn' c hcS
        simp [hcS]
        omega
      · simpa [hcS] using hpos c
    have h := sum_le_sum (s := (univ:Finset (Fin 7))) (fun c _ => hpoint c)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter] at h
    have hE : univ.filter (fun c => c∈S)=S := by ext c; simp
    rw [hE,sum_const,nsmul_eq_mul,hS,card_univ,Fintype.card_fin,hsum] at h
    omega
  obtain ⟨c,hcS,hm⟩ := hgood
  have hma := (mem_filter.mp hcS).2
  have ha : a∈univ.filter (fun v : V => φ.Missing v c) := mem_filter.mpr ⟨mem_univ _,hma⟩
  have hM : univ.filter (fun v : V => φ.Missing v c) = {a} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr ha) (by change m c≤_; rw [hm,card_singleton])).symm
  let J := φ.colourMatching c (G.deleteEdges_le _)
  refine ⟨J,φ.colourMatching_isMatching c (G.deleteEdges_le _),?_⟩
  ext v
  change (∃ w,∃ f : (FanRoot G a b).Adj v w, φ.colour f=c) ↔ v≠a
  have hmem : φ.Missing v c ↔ v=a := by
    have h : v∈univ.filter (fun v : V => φ.Missing v c) ↔ v∈({a}:Finset V) := by rw [hM]
    simpa using h
  constructor
  · rintro ⟨w,f,hf⟩ hv
    have hmiss := hmem.mpr hv
    exact hmiss f hf
  · intro hv
    by_contra hn
    have hmiss : φ.Missing v c := by
      intro w f hf
      exact hn ⟨w,f,hf⟩
    exact hv (hmem.mp hmiss)

end Main7A2.Lean0R152
#print axioms Main7A2.Lean0R152.exposed_quartic_matching
