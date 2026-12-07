import Main7A2.CrossGroupMixedSixShore
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.CrossGroupMixed
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The five-six case of R92: a cross-edge budget of ten forces
all five six-vertices to induce a clique. -/
theorem five_six_clique_of_cross_budget (W Q : Finset V)
    (hW : W.card=5) (hd : ∀ w∈W, G.degree w=6)
    (hN : ∀ w∈W, ∀ v, G.Adj w v → v∈W∪Q)
    (hI : (∑ w∈W,(Q.filter (G.Adj w)).card)≤10) :
    ∀ a∈W, ∀ b∈W, a≠b → G.Adj a b := by
  classical
  let t (w : V) := (Q.filter (G.Adj w)).card
  have hI' : (∑ w∈W,t w)≤10 := hI
  have hlow (w : V) (hw : w∈W) : 2≤t w := by
    have hs : G.neighborFinset w⊆(W.erase w)∪Q.filter (G.Adj w) := by
      intro v hv
      have e := (G.mem_neighborFinset w v).1 hv
      rcases mem_union.mp (hN w hw v e) with h|h
      · exact mem_union_left _ (mem_erase.mpr ⟨e.ne.symm,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h,e⟩)
    have h := (card_le_card hs).trans (card_union_le _ _)
    rw [G.card_neighborFinset_eq_degree,hd w hw,card_erase_of_mem hw,hW] at h
    change 6≤5-1+t w at h
    omega
  have heq (w : V) (hw : w∈W) : t w=2 := by
    have hsum : 8≤∑ v∈W.erase w,t v := by
      have h := sum_le_sum (s:=W.erase w) (f:=fun _ => (2:ℕ))
        (g:=t) (fun v hv => hlow v (mem_erase.mp hv).2)
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem hw,hW] at h
      exact h
    have he := sum_erase_add (s:=W) (f:=t) hw
    have hl := hlow w hw
    omega
  intro a ha b hb hab
  by_contra hn
  have hsub : G.neighborFinset a⊆((W.erase a).erase b)∪Q.filter (G.Adj a) := by
    intro v hv
    have e := (G.mem_neighborFinset a v).1 hv
    rcases mem_union.mp (hN a ha v e) with h|h
    · exact mem_union_left _ (mem_erase.mpr ⟨fun hvb => hn (hvb ▸ e),
        mem_erase.mpr ⟨e.ne.symm,h⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,e⟩)
  have hb' : b∈W.erase a := mem_erase.mpr ⟨hab.symm,hb⟩
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [G.card_neighborFinset_eq_degree,hd a ha,card_erase_of_mem hb',
    card_erase_of_mem ha,hW] at h
  change 6≤5-1-1+t a at h
  have ht := heq a ha
  omega

/-- All actual full-high population cases have a matching covering
all but at most one original six-vertex, under the R92 structural
support and cross-budget premises. -/
theorem actual_full_high_population_matching (hc : SevenCritical G)
    (L W : Finset V) (x : ↥L) (k : ℕ)
    (hcases : (k=2 ∧ (W.card=0 ∨ W.card=1)) ∨
      (k=3 ∧ (W.card=1 ∨ W.card=2 ∨ W.card=5)))
    (hL : L.card=k+1) (hx : G.degree x=5)
    (hfour : ∀ a : ↥L, a≠x → G.degree a=4)
    (hfull : ∀ a : ↥L, ∀ q, G.Adj a q → G.degree q=7)
    (hWdeg : ∀ w∈W, G.degree w=6)
    (hQ : (univ.filter (fun v : V => G.degree v=7)).card=2*k+3)
    (hcover : L∪(univ.filter (fun v : V => G.degree v=7))∪W=univ)
    (hcap : ∀ q∈(univ.filter (fun v : V => G.degree v=7)),
      (univ.filter (fun a : ↥L => G.Adj a q)).card≤2)
    (hbudget : ∀ a : ↥L, a≠x →
      ((G.neighborFinset a)∩((univ.erase x).erase a).biUnion
        (fun b : ↥L => G.neighborFinset b)).card≤2)
    (hI : W.card=5 → (∑ w∈W,
      ((univ.filter (fun v : V => G.degree v=7)).filter (G.Adj w)).card)≤10) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      ∃ E : Finset V, E⊆W ∧ E.card≤1 ∧ M.verts=(↑(univ\E) : Set V) := by
  classical
  let Q := univ.filter (fun v : V => G.degree v=7)
  have hlow (v : V) (hv : v∈L) : G.degree v=4 ∨ G.degree v=5 := by
    let a : ↥L := ⟨v,hv⟩
    by_cases h : a=x
    · right
      have he := hx
      rw [← h] at he
      exact he
    · exact Or.inl (hfour a h)
  have hLQ : Disjoint L Q := by
    apply disjoint_left.mpr
    intro v hl hq
    have h7 := (mem_filter.mp hq).2
    rcases hlow v hl with h|h <;> omega
  have hLW : Disjoint L W := by
    apply disjoint_left.mpr
    intro v hl hw
    have h6 := hWdeg v hw
    rcases hlow v hl with h|h <;> omega
  have hQW : Disjoint Q W := by
    apply disjoint_left.mpr
    intro v hq hw
    have h7 := (mem_filter.mp hq).2
    have h6 := hWdeg v hw
    omega
  have hk : k=2 ∨ k=3 := hcases.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hWQ (w : V) (hw : w∈W) : ∃ q∈Q, G.Adj w q := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0<(G.neighborFinset w).card by
      rw [G.card_neighborFinset_eq_degree,hWdeg w hw]; decide)
    have h := full_shore_val hc ((G.mem_neighborFinset w z).1 hz)
    change 8≤G.degree z+(Q.filter (G.Adj w)).card at h
    have hmax := hc.max_degree_le z
    obtain ⟨q,hq⟩ := card_pos.mp (show 0<(Q.filter (G.Adj w)).card by omega)
    exact ⟨q,(mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
  have hN (w : V) (hw : w∈W) (v : V) (e : G.Adj w v) : v∈W∪Q := by
    have hu : v∈L∪Q∪W := by
      rw [hcover]
      exact mem_univ _
    rcases mem_union.mp hu with hu|hu
    · rcases mem_union.mp hu with hl|hq
      · have h7 := hfull ⟨v,hl⟩ w e.symm
        have h6 := hWdeg w hw
        omega
      · exact mem_union_right _ hq
    · exact mem_union_left _ hu
  have hcl (h5 : W.card=5) := five_six_clique_of_cross_budget W Q h5 hWdeg hN (hI h5)
  have hshore (R : Finset V) (hR : R⊆Q) (hRc : R.card=k+5) :
      ∃ J : G.Subgraph, J.IsMatching ∧ J.verts=(↑(L∪R) : Set V) :=
    actual_full_high_matching_of_support_bounds hc L R x k hk hL hx hfour hfull
      hQ hR hRc hcap hbudget
  obtain ⟨M,hM,E,hE,hEc,hMV⟩ :=
    attach_six_shore L Q W k hLQ hLW hQW hQ hcases hWQ hcl hshore
  refine ⟨M,hM,E,hE,hEc,?_⟩
  rw [hMV,hcover]
end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.five_six_clique_of_cross_budget
#print axioms Main7A2.CrossGroupMixed.actual_full_high_population_matching
