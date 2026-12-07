import Main7A2.CrossGroupRetainedDegreeLight

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Main7A2.CrossGroupMixed
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {M : G.Subgraph} [DecidableRel (G.deleteEdges M.edgeSet).Adj]

private theorem neighboursIn_card_light_v3
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) (v : V) :
    neighboursIn H A v = (A.filter (H.Adj v)).card := by
  simp [Main7.neighboursIn]

/-- In the full-high 4-low/9-full population, deleting a matching
which covers every low owner and all but at most one six-vertex
leaves every nonfull host vertex with strict full-neighbour support. -/
theorem full_high_strict_cut_light_v3
    (hc : SevenCritical G) (L W E : Finset V) (x : ↥L)
    (hLW : Disjoint L W)
    (hQW : Disjoint (univ.filter (fun v : V => G.degree v=7)) W)
    (hx : G.degree (x:V)=5)
    (hfour : ∀ a : ↥L, a≠x → G.degree (a:V)=4)
    (hWdeg : ∀ w∈W, G.degree w=6)
    (hWcard : W.card≤5)
    (hcover : L ∪ (univ.filter (fun v : V => G.degree v=7)) ∪ W=univ)
    (hfull : ∀ a : ↥L, ∀ q, G.Adj (a:V) q → G.degree q=7)
    (hm : M.IsMatching)
    (hE : E⊆W)
    (hMV : M.verts=(↑(univ\E) : Set V))
    (hmin : ∀ v, 4≤G.degree v) :
    ∀ v, v∉(univ.filter (fun z : V => (G.deleteEdges M.edgeSet).degree z=6)) →
      5-((G.deleteEdges M.edgeSet).degree v:ℤ) <
        neighboursIn (G.deleteEdges M.edgeSet)
          (univ.filter (fun z : V => (G.deleteEdges M.edgeSet).degree z=6)) v := by
  classical
  let H : SimpleGraph V := G.deleteEdges M.edgeSet
  let Q : Finset V := univ.filter (fun v : V => G.degree v=7)
  let QH : Finset V := univ.filter (fun v : V => H.degree v=6)
  change ∀ v, v∉QH → 5-(H.degree v:ℤ)<neighboursIn H QH v

  have hclass (v : V) : H.degree v=6 ↔ G.degree v=7 ∨ v∈E := by
    simpa [H] using (retained_classes_light hc hm E
      (fun z hz => hWdeg z (hE hz)) hMV hmin v).2.2.2
  have hQH : QH=Q∪E := by
    ext v
    simp [QH,Q,hclass v]
  have hQsub : Q⊆QH := by
    intro q hq
    rw [hQH]
    exact mem_union_left _ hq
  have hEsub : E⊆QH := by
    intro e he
    rw [hQH]
    exact mem_union_right _ he

  have hLdegree (v : V) (hv : v∈L) : G.degree v=4 ∨ G.degree v=5 := by
    let a : ↥L := ⟨v,hv⟩
    by_cases ha : a=x
    · right
      have hvx : v=(x:V) := congrArg Subtype.val ha
      rw [hvx]
      exact hx
    · exact Or.inl (hfour a ha)

  have hLrow (v : V) (hv : v∈L) :
      neighboursIn H QH v = H.degree v := by
    have hsub : H.neighborFinset v⊆QH := by
      intro q hq
      have eH : H.Adj v q := (SimpleGraph.mem_neighborFinset H v q).1 hq
      have eG : G.Adj v q := (SimpleGraph.deleteEdges_adj.mp eH).1
      have h7 := hfull ⟨v,hv⟩ q eG
      exact hQsub (mem_filter.mpr ⟨mem_univ _,h7⟩)
    have hfilter : QH.filter (H.Adj v)=H.neighborFinset v := by
      ext q
      constructor
      · intro hq
        exact (SimpleGraph.mem_neighborFinset H v q).mpr (mem_filter.mp hq).2
      · intro hq
        refine mem_filter.mpr ⟨?_,(SimpleGraph.mem_neighborFinset H v q).mp hq⟩
        exact hsub hq
    rw [neighboursIn_card_light_v3 H QH v,hfilter,SimpleGraph.card_neighborFinset_eq_degree]

  have hWrowG (v : V) (hv : v∈W) :
      2≤(Q.filter (G.Adj v)).card := by
    have hnoL : ∀ a∈L, ¬G.Adj v a := by
      intro a ha e
      have h7 := hfull ⟨a,ha⟩ v e.symm
      have h6 := hWdeg v hv
      omega
    have hsplit : G.neighborFinset v =
        (Q.filter (G.Adj v)) ∪ (W.filter (G.Adj v)) := by
      ext q
      simp only [SimpleGraph.mem_neighborFinset,mem_union,mem_filter]
      constructor
      · intro e
        have hq : q∈L∪Q∪W := by
          have hqU : q∈univ := mem_univ q
          rw [← hcover] at hqU
          simpa [Q] using hqU
        rcases mem_union.mp hq with hLQ|hW
        · rcases mem_union.mp hLQ with hL|hQ
          · exact False.elim (hnoL q hL e)
          · exact Or.inl ⟨hQ,e⟩
        · exact Or.inr ⟨hW,e⟩
      · rintro (⟨_,e⟩|⟨_,e⟩)
        · exact e
        · exact e
    have hdis : Disjoint (Q.filter (G.Adj v)) (W.filter (G.Adj v)) := by
      apply disjoint_left.mpr
      intro q hq hqW
      exact (disjoint_left.mp hQW) (mem_filter.mp hq).1 (mem_filter.mp hqW).1
    have hWsub : W.filter (G.Adj v)⊆W.erase v := by
      intro q hq
      obtain ⟨hqW,e⟩ := mem_filter.mp hq
      have hne : q≠v := by
        intro he
        subst q
        exact (G.ne_of_adj e) rfl
      exact mem_erase.mpr ⟨hne,hqW⟩
    have hWbound := card_le_card hWsub
    have hWrow : (W.filter (G.Adj v)).card≤4 := by
      rw [card_erase_of_mem hv] at hWbound
      omega
    have hdeg : (G.neighborFinset v).card=6 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree,hWdeg v hv]
    rw [hsplit,card_union_of_disjoint hdis] at hdeg
    omega

  have hWrowH (v : V) (hv : v∈W) :
      0<neighboursIn H QH v := by
    have hrow := hWrowG v hv
    have hloss := retained_row_loss_light hm Q v
    change (Q.filter (G.Adj v)).card≤(Q.filter (H.Adj v)).card+1 at hloss
    have hrowH : 1≤(Q.filter (H.Adj v)).card := by omega
    have hsub : Q.filter (H.Adj v)⊆QH.filter (H.Adj v) := by
      intro q hq
      exact mem_filter.mpr ⟨hQsub (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
    have hle := card_le_card hsub
    rw [neighboursIn_card_light_v3 H QH v]
    omega

  intro v hvnot
  have hvcover : v∈L ∨ v∈Q ∨ v∈W := by
    have hvU : v∈univ := mem_univ v
    rw [← hcover] at hvU
    simpa [Q] using hvU
  rcases hvcover with hvL|hvQ|hvW
  · have hdeg := hLdegree v hvL
    have hmem : v∈M.verts := by
      rw [hMV]
      apply mem_sdiff.mpr
      refine ⟨mem_univ _,?_⟩
      intro hvE
      exact (disjoint_left.mp hLW) hvL (hE hvE)
    have hHdeg : H.degree v=3 ∨ H.degree v=4 := by
      have hd := retained_degree_light hm v
      have hd' : H.degree v+1=G.degree v := by simpa [H,hmem] using hd
      rcases hdeg with h4|h5 <;> omega
    rw [hLrow v hvL]
    rcases hHdeg with h3|h4 <;> omega
  · exact False.elim (hvnot (hQsub hvQ))
  · by_cases hvE : v∈E
    · exact False.elim (hvnot (hEsub hvE))
    · have hmem : v∈M.verts := by
        rw [hMV]
        exact mem_sdiff.mpr ⟨mem_univ _,hvE⟩
      have hHdeg : H.degree v=5 := by
        have hd := retained_degree_light hm v
        have hd' : H.degree v+1=G.degree v := by simpa [H,hmem] using hd
        have h6 := hWdeg v hvW
        omega
      have hpos := hWrowH v hvW
      rw [hHdeg]
      norm_num
      exact hpos

end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.full_high_strict_cut_light_v3
