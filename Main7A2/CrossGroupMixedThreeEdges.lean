import Main7A2.CrossGroupMixedShoreMatching

open Finset
namespace Main7A2.CrossGroupMixed
variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- R92's three-edge lemma, directly on the full shore. -/
theorem three_disjoint_edges (Q : Finset V)
    (hQ : 7≤Q.card)
    (hmin : ∀ v∈Q, 3≤(Q.filter (G.Adj v)).card) :
    ∃ a b c d e f : V,
      G.Adj a b ∧ G.Adj c d ∧ G.Adj e f ∧
      ({a,b}:Finset V)⊆Q ∧ ({c,d}:Finset V)⊆Q ∧ ({e,f}:Finset V)⊆Q ∧
      Disjoint ({a,b}:Finset V) {c,d} ∧
      Disjoint ({a,b}:Finset V) {e,f} ∧
      Disjoint ({c,d}:Finset V) {e,f} := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<Q.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0<(Q.filter (G.Adj a)).card by
    have := hmin a ha
    omega)
  obtain ⟨hbQ,hab⟩ := mem_filter.mp hb
  let A : Finset V := {a,b}
  have hA : A.card=2 := by simp [A,hab.ne]
  obtain ⟨c,hc,hcA⟩ := exists_mem_notMem_of_card_lt_card (show A.card<Q.card by omega)
  obtain ⟨d,hd,hdA⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card<(Q.filter (G.Adj c)).card by have := hmin c hc; omega)
  obtain ⟨hdQ,hcd⟩ := mem_filter.mp hd
  let B : Finset V := {c,d}
  have hB : B.card=2 := by simp [B,hcd.ne]
  have hAB : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    rcases mem_insert.mp hy with h|h
    · exact hcA (h ▸ hx)
    · exact hdA ((mem_singleton.mp h) ▸ hx)
  have pair_sub (x y : V) (hx : x∈Q) (hy : y∈Q) : ({x,y}:Finset V)⊆Q := by
    intro z hz
    rcases mem_insert.mp hz with h|h
    · exact h.symm ▸ hx
    · exact (mem_singleton.mp h).symm ▸ hy
  have hAQ : A⊆Q := pair_sub a b ha hbQ
  have hBQ : B⊆Q := pair_sub c d hc hdQ
  let S := A∪B
  have hS : S.card=4 := by rw [card_union_of_disjoint hAB,hA,hB]
  have hSQ : S⊆Q := union_subset hAQ hBQ
  obtain ⟨u,hu,huS⟩ := exists_mem_notMem_of_card_lt_card (show S.card<Q.card by omega)
  obtain ⟨v,hv,hvS'⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert u S).card<Q.card by rw [card_insert_of_notMem huS,hS]; omega)
  have hvS : v∉S := fun h => hvS' (mem_insert_of_mem h)
  have huv : u≠v := fun h => hvS' (mem_insert.mpr (Or.inl h.symm))
  by_contra hn
  have hout (x y : V) (hx : x∈Q) (hy : y∈Q) (hxS : x∉S) (hyS : y∉S) :
      ¬ G.Adj x y := by
    intro h
    have hXY : ({x,y}:Finset V)⊆Q := pair_sub x y hx hy
    have hs : Disjoint S ({x,y}:Finset V) := by
      apply disjoint_left.mpr
      intro z hz hz'
      rcases mem_insert.mp hz' with he|he
      · exact hxS (he ▸ hz)
      · exact hyS ((mem_singleton.mp he) ▸ hz)
    exact hn ⟨a,b,c,d,x,y,hab,hcd,h,hAQ,hBQ,hXY,hAB,
      disjoint_left.mpr (fun z hz hz' => disjoint_left.mp hs (mem_union_left _ hz) hz'),
      disjoint_left.mpr (fun z hz hz' => disjoint_left.mp hs (mem_union_right _ hz) hz')⟩
  have hrow (x : V) (hx : x∈Q) (hxS : x∉S) : Q.filter (G.Adj x)⊆S := by
    intro y hy
    obtain ⟨hyQ,hxy⟩ := mem_filter.mp hy
    by_contra h
    exact hout x y hx hyQ hxS h hxy
  have hhit (x : V) (hx : x∈Q) (hxS : x∉S) :
      (G.Adj x a ∨ G.Adj x b) ∧ (G.Adj x c ∨ G.Adj x d) := by
    have h3 := hmin x hx
    have hr := hrow x hx hxS
    constructor
    · by_contra h
      have hsub : Q.filter (G.Adj x)⊆B := by
        intro z hz
        rcases mem_union.mp (hr hz) with hzA|hzB
        · exfalso
          rcases mem_insert.mp hzA with he|he
          · exact h (Or.inl (he ▸ (mem_filter.mp hz).2))
          · exact h (Or.inr ((mem_singleton.mp he) ▸ (mem_filter.mp hz).2))
        · exact hzB
      have := card_le_card hsub
      omega
    · by_contra h
      have hsub : Q.filter (G.Adj x)⊆A := by
        intro z hz
        rcases mem_union.mp (hr hz) with hzA|hzB
        · exact hzA
        · exfalso
          rcases mem_insert.mp hzB with he|he
          · exact h (Or.inl (he ▸ (mem_filter.mp hz).2))
          · exact h (Or.inr ((mem_singleton.mp he) ▸ (mem_filter.mp hz).2))
      have := card_le_card hsub
      omega
  have hdouble : (G.Adj u a ∧ G.Adj u b) ∨ (G.Adj u c ∧ G.Adj u d) := by
    by_contra h
    have h3 := hmin u hu
    have hsplit : (Q.filter (G.Adj u)).card =
        (A.filter (G.Adj u)).card+(B.filter (G.Adj u)).card := by
      have he : Q.filter (G.Adj u) = A.filter (G.Adj u)∪B.filter (G.Adj u) := by
        ext z
        simp only [mem_filter,mem_union]
        constructor
        · intro hz
          rcases mem_union.mp (hrow u hu huS (mem_filter.mpr hz)) with ha'|hb'
          · exact Or.inl ⟨ha',hz.2⟩
          · exact Or.inr ⟨hb',hz.2⟩
        · rintro (⟨ha',hz⟩|⟨hb',hz⟩)
          · exact ⟨hAQ ha',hz⟩
          · exact ⟨hBQ hb',hz⟩
      rw [he,card_union_of_disjoint (disjoint_left.mpr (fun z hz hw =>
        disjoint_left.mp hAB (mem_filter.mp hz).1 (mem_filter.mp hw).1))]
    have small (p q : V) (hnp : ¬ (G.Adj u p ∧ G.Adj u q)) :
        (({p,q}:Finset V).filter (G.Adj u)).card≤1 := by
      by_cases hp : G.Adj u p
      · have hq : ¬ G.Adj u q := fun hq => hnp ⟨hp,hq⟩
        have hs : ({p,q}:Finset V).filter (G.Adj u)⊆{p} := by
          intro z hz
          obtain ⟨hm,he⟩ := mem_filter.mp hz
          rcases mem_insert.mp hm with hz|hz
          · exact mem_singleton.mpr hz
          · exact (hq ((mem_singleton.mp hz) ▸ he)).elim
        simpa using card_le_card hs
      · have hs : ({p,q}:Finset V).filter (G.Adj u)⊆{q} := by
          intro z hz
          obtain ⟨hm,he⟩ := mem_filter.mp hz
          rcases mem_insert.mp hm with hz|hz
          · exact (hp (hz ▸ he)).elim
          · exact hz
        simpa using card_le_card hs
    have h1 : (A.filter (G.Adj u)).card≤1 := small a b (fun h' => h (Or.inl h'))
    have h2 : (B.filter (G.Adj u)).card≤1 := small c d (fun h' => h (Or.inr h'))
    omega
  have hua : u≠a := fun h => huS (mem_union_left _ (by simp [A,h]))
  have hub : u≠b := fun h => huS (mem_union_left _ (by simp [A,h]))
  have huc : u≠c := fun h => huS (mem_union_right _ (by simp [B,h]))
  have hud : u≠d := fun h => huS (mem_union_right _ (by simp [B,h]))
  have hva : v≠a := fun h => hvS (mem_union_left _ (by simp [A,h]))
  have hvb : v≠b := fun h => hvS (mem_union_left _ (by simp [A,h]))
  have hvc : v≠c := fun h => hvS (mem_union_right _ (by simp [B,h]))
  have hvd : v≠d := fun h => hvS (mem_union_right _ (by simp [B,h]))
  have hac : a≠c := fun h => hcA (by simp [A,← h])
  have had : a≠d := fun h => hdA (by simp [A,← h])
  have hbc : b≠c := fun h => hcA (by simp [A,← h])
  have hbd : b≠d := fun h => hdA (by simp [A,← h])
  rcases hdouble with ⟨huae,hube⟩|⟨huce,hude⟩
  · rcases (hhit v hv hvS).1 with hvae|hvbe
    · exact hn ⟨u,b,v,a,c,d,hube,hvae,hcd,pair_sub u b hu hbQ,pair_sub v a hv ha,hBQ,
        by simp [disjoint_left,huv,hua,hvb.symm,hab.ne.symm],
        by simp [disjoint_left,huc,hud,hbc,hbd],
        by simp [disjoint_left,hvc,hvd,hac,had]⟩
    · exact hn ⟨u,a,v,b,c,d,huae,hvbe,hcd,pair_sub u a hu ha,pair_sub v b hv hbQ,hBQ,
        by simp [disjoint_left,huv,hub,hva.symm,hab.ne],
        by simp [disjoint_left,huc,hud,hac,had],
        by simp [disjoint_left,hvc,hvd,hbc,hbd]⟩
  · rcases (hhit v hv hvS).2 with hvce|hvde
    · exact hn ⟨u,d,v,c,a,b,hude,hvce,hab,pair_sub u d hu hdQ,pair_sub v c hv hc,hAQ,
        by simp [disjoint_left,huv,huc,hvd.symm,hcd.ne.symm],
        by simp [disjoint_left,hua,hub,had.symm,hbd.symm],
        by simp [disjoint_left,hva,hvb,hac.symm,hbc.symm]⟩
    · exact hn ⟨u,c,v,d,a,b,huce,hvde,hab,pair_sub u c hu hc,pair_sub v d hv hdQ,hAQ,
        by simp [disjoint_left,huv,hud,hvc.symm,hcd.ne],
        by simp [disjoint_left,hua,hub,hac.symm,hbc.symm],
        by simp [disjoint_left,hva,hvb,had.symm,hbd.symm]⟩
end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.three_disjoint_edges
