import Main7A2.CrossGroupMixedShoreClosedGeometry
open Finset Main7
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.CrossGroupMixed
variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem glue_on_disjoint {A B : Finset V}
    (hAB : Disjoint A B) (J K : G.Subgraph)
    (hJ : J.IsMatching) (hK : K.IsMatching)
    (hJV : J.verts=(↑A : Set V)) (hKV : K.verts=(↑B : Set V)) :
    (J⊔K).IsMatching ∧ (J⊔K).verts=(↑(A∪B) : Set V) := by
  have hd : Disjoint J.support K.support := by
    rw [hJ.support_eq_verts,hK.support_eq_verts,hJV,hKV]
    exact Set.disjoint_left.mpr (fun v hv hw => disjoint_left.mp hAB hv hw)
  refine ⟨hJ.sup hK hd,?_⟩
  rw [SimpleGraph.Subgraph.verts_sup,hJV,hKV]
  simp

/-- Four vertices inducing a clique can be completely matched internally. -/
theorem four_clique_matching (A : Finset V) (hA : A.card=4)
    (hcl : ∀ a∈A, ∀ b∈A, a≠b → G.Adj a b) :
    ∃ J : G.Subgraph, J.IsMatching ∧ J.verts=(↑A : Set V) := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
  obtain ⟨b,hb,hba⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a}:Finset V).card<A.card by simp [hA])
  have hab : a≠b := fun h => hba (mem_singleton.mpr h.symm)
  let B : Finset V := {a,b}
  have hB : B.card=2 := by simp [B,hab]
  have hBA : B⊆A := by
    intro v hv
    rcases mem_insert.mp hv with h|h
    · exact h.symm ▸ ha
    · exact (mem_singleton.mp h).symm ▸ hb
  have hC : (A\B).card=2 := by
    have h := card_sdiff_add_card_eq_card hBA
    omega
  obtain ⟨c,d,hcd,hpair⟩ := card_eq_two.mp hC
  have hc : c∈A\B := by rw [hpair]; simp
  have hd : d∈A\B := by rw [hpair]; simp
  have hdis : Disjoint B ({c,d}:Finset V) := by
    rw [← hpair]
    exact disjoint_left.mpr (fun v hv hw => (mem_sdiff.mp hw).2 hv)
  obtain ⟨J,hJ,hJV⟩ := two_edge_reserve (hcl a ha b hb hab)
    (hcl c (mem_sdiff.mp hc).1 d (mem_sdiff.mp hd).1 hcd) hdis
  refine ⟨J,hJ,?_⟩
  have hu : B∪({c,d}:Finset V)=A := by
    rw [← hpair]
    ext v
    simp only [mem_union,mem_sdiff]
    constructor
    · exact fun h => h.elim (fun h => hBA h) And.left
    · intro hv
      by_cases h : v∈B
      · exact Or.inl h
      · exact Or.inr ⟨hv,h⟩
  rw [← hu]
  exact hJV

/-- Attach the six-vertices in exactly the five R92 full-high
population cases. Every low and full vertex is covered; only a
six-vertex may be exposed, and at most one is exposed. -/
theorem attach_six_shore (L Q W : Finset V) (k : ℕ)
    (hLQ : Disjoint L Q) (hLW : Disjoint L W) (hQW : Disjoint Q W)
    (hQ : Q.card=2*k+3)
    (hcases : (k=2 ∧ (W.card=0 ∨ W.card=1)) ∨
      (k=3 ∧ (W.card=1 ∨ W.card=2 ∨ W.card=5)))
    (hWQ : ∀ w∈W, ∃ q∈Q, G.Adj w q)
    (hcl : W.card=5 → ∀ a∈W, ∀ b∈W, a≠b → G.Adj a b)
    (hshore : ∀ R : Finset V, R⊆Q → R.card=k+5 →
      ∃ J : G.Subgraph, J.IsMatching ∧ J.verts=(↑(L∪R) : Set V)) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      ∃ E : Finset V, E⊆W ∧ E.card≤1 ∧
        M.verts=(↑((L∪Q∪W)\E) : Set V) := by
  classical
  rcases hcases with ⟨hk,hW⟩|⟨hk,hW⟩
  · obtain ⟨J,hJ,hJV⟩ := hshore Q (Subset.rfl) (by omega)
    refine ⟨J,hJ,W,Subset.rfl,by omega,?_⟩
    rw [hJV]
    congr 1
    ext v
    simp only [mem_sdiff,mem_union]
    constructor
    · intro h
      exact ⟨Or.inl h,fun hw => h.elim
        (fun hl => disjoint_left.mp hLW hl hw)
        (fun hq => disjoint_left.mp hQW hq hw)⟩
    · rintro ⟨h,hn⟩
      exact h.resolve_right hn
  · obtain ⟨w,hw⟩ := card_pos.mp (show 0<W.card by omega)
    obtain ⟨q,hq,ewq⟩ := hWQ w hw
    let R := Q.erase q
    have hR : R⊆Q := erase_subset _ _
    have hRc : R.card=k+5 := by
      rw [card_erase_of_mem hq]
      omega
    obtain ⟨J,hJ,hJV⟩ := hshore R hR hRc
    let K := G.subgraphOfAdj ewq
    have hK := SimpleGraph.Subgraph.IsMatching.subgraphOfAdj ewq
    have hKV : K.verts=(↑({w,q}:Finset V) : Set V) := by
      ext v
      simp [K,SimpleGraph.subgraphOfAdj_verts]
    have hdis : Disjoint (L∪R) ({w,q}:Finset V) := by
      apply disjoint_left.mpr
      intro v hv hv'
      rcases mem_insert.mp hv' with he|he
      · subst v
        exact (mem_union.mp hv).elim (fun h => disjoint_left.mp hLW h hw)
          (fun h => disjoint_left.mp hQW (hR h) hw)
      · have he' := mem_singleton.mp he
        subst v
        exact (mem_union.mp hv).elim (fun h => disjoint_left.mp hLQ h hq)
          (fun h => (mem_erase.mp h).1 rfl)
    obtain ⟨hJK,hJKV⟩ := glue_on_disjoint hdis J K hJ hK hJV hKV
    have hU : (L∪R)∪({w,q}:Finset V)=L∪Q∪{w} := by
      ext v
      simp only [R,mem_union,mem_erase,mem_insert,mem_singleton]
      constructor
      · rintro ((hl|⟨_,hq'⟩)|(he|he))
        · exact Or.inl (Or.inl hl)
        · exact Or.inl (Or.inr hq')
        · exact Or.inr he
        · exact Or.inl (Or.inr (he.symm ▸ hq))
      · rintro ((hl|hq')|he)
        · exact Or.inl (Or.inl hl)
        · by_cases hvq : v=q
          · exact Or.inr (Or.inr hvq)
          · exact Or.inl (Or.inr ⟨hvq,hq'⟩)
        · exact Or.inr (Or.inl he)
    rw [hU] at hJKV
    let B := W.erase w
    have hB : B⊆W := erase_subset _ _
    have hb := card_erase_of_mem hw
    change B.card=W.card-1 at hb
    by_cases h5 : W.card=5
    · obtain ⟨F,hF,hFV⟩ := four_clique_matching B (by omega)
        (fun a ha b hb hne => hcl h5 a (hB ha) b (hB hb) hne)
      have hd : Disjoint (L∪Q∪{w}) B := by
        apply disjoint_left.mpr
        intro v hv hvB
        rcases mem_union.mp hv with hv|hv
        · rcases mem_union.mp hv with hv|hv
          · exact disjoint_left.mp hLW hv (hB hvB)
          · exact disjoint_left.mp hQW hv (hB hvB)
        · exact (mem_erase.mp hvB).1 (mem_singleton.mp hv)
      obtain ⟨hM,hMV⟩ := glue_on_disjoint hd (J⊔K) F hJK hF hJKV hFV
      refine ⟨(J⊔K)⊔F,hM,∅,empty_subset _,by simp,?_⟩
      rw [hMV]
      congr 1
      ext v
      simp only [B,mem_union,mem_sdiff,notMem_empty,not_false_eq_true,and_true,mem_singleton,mem_erase]
      constructor
      · rintro (((hl|hq')|he)|⟨_,hv⟩)
        · exact Or.inl (Or.inl hl)
        · exact Or.inl (Or.inr hq')
        · exact Or.inr (he.symm ▸ hw)
        · exact Or.inr hv
      · rintro ((hl|hq')|hv)
        · exact Or.inl (Or.inl (Or.inl hl))
        · exact Or.inl (Or.inl (Or.inr hq'))
        · by_cases he : v=w
          · exact Or.inl (Or.inr he)
          · exact Or.inr ⟨he,hv⟩
    · refine ⟨J⊔K,hJK,B,hB,by omega,?_⟩
      rw [hJKV]
      congr 1
      ext v
      simp only [B,mem_sdiff,mem_union,mem_singleton,mem_erase]
      constructor
      · intro h
        refine ⟨?_,?_⟩
        · exact h.elim Or.inl (fun he => Or.inr (he.symm ▸ hw))
        · intro hn
          rcases h with h|he
          · exact h.elim (fun hl => disjoint_left.mp hLW hl hn.2)
              (fun hq' => disjoint_left.mp hQW hq' hn.2)
          · exact hn.1 he
      · rintro ⟨h,hn⟩
        rcases h with h|hv
        · exact Or.inl h
        · exact Or.inr (by by_contra he; exact hn ⟨he,hv⟩)
end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.four_clique_matching
#print axioms Main7A2.CrossGroupMixed.attach_six_shore
