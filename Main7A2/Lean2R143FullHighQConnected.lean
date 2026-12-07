import Main7A2.CrossGroupRetainedDegreeLight
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open Finset Main7
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2.Lean2R143
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem matching_partner_image (M : G.Subgraph) (hM : M.IsMatching)
    (L Q : Finset V) (hLcover : (↑L : Set V) ⊆ M.verts)
    (hfull : ∀ a∈L, ∀ q, G.Adj a q → q∈Q) :
    ∃ R : Finset V, R ⊆ Q ∧ L.card ≤ R.card ∧
      ∀ q∈R, ∃ a∈L, M.Adj a q := by
  classical
  let f : ↥L → V := fun a => (hM (hLcover a.property)).choose
  have hfAdj (a : ↥L) : M.Adj a (f a) :=
    (hM (hLcover a.property)).choose_spec.1
  have hfQ (a : ↥L) : f a∈Q :=
    hfull a a.property (f a) (M.adj_sub (hfAdj a))
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact hM.eq_of_adj_right (hfAdj a) (hab ▸ hfAdj b)
  let R : Finset V := L.attach.image f
  refine ⟨R, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
    exact hfQ a
  · change L.card ≤ (L.attach.image f).card
    rw [Finset.card_image_of_injective _ hinj]
    simp
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨a.val,a.property,hfAdj a⟩


private theorem small_cut_impossible (k : ℕ) (hk : k=2 ∨ k=3)
    (L Q S : Finset V) (M : G.Subgraph) (hM : M.IsMatching)
    (hLcard : L.card=k+1)
    (hLQ : Disjoint L Q)
    (hLcover : (↑L : Set V) ⊆ M.verts)
    (hfull : ∀ a∈L, ∀ q, G.Adj a q → q∈Q)
    (hQcard : Q.card=2*k+3)
    (hQdeg : ∀ q∈Q, 4≤(Q.filter (G.Adj q)).card)
    (hSsub : S⊆Q) (hSne : S.Nonempty) (hScard : S.card≤4)
    (hcut : ∀ q∈S, ∀ r∈Q\S,
      ¬(G.deleteEdges M.edgeSet).Adj q r) : False := by
  classical
  let X (q : V) := (Q\S).filter (G.Adj q)

  have hcrossM (q : V) (hq : q∈S) (r : V) (hr : r∈X q) :
      M.Adj q r := by
    have hrQS : r∈Q\S := (mem_filter.mp hr).1
    have e : G.Adj q r := (mem_filter.mp hr).2
    have hnot := hcut q hq r hrQS
    by_contra hMqr
    apply hnot
    exact SimpleGraph.deleteEdges_adj.mpr
      ⟨e,fun he => hMqr (SimpleGraph.Subgraph.mem_edgeSet.mp he)⟩

  have hXle (q : V) (hq : q∈S) : (X q).card≤1 := by
    by_contra hle
    have htwo : 1<(X q).card := by omega
    obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0<(X q).card by omega)
    obtain ⟨s,hs,hsnot⟩ := exists_mem_notMem_of_card_lt_card
      (show ({r}:Finset V).card<(X q).card by simp; omega)
    have hrs : r≠s := fun he => hsnot (mem_singleton.mpr he.symm)
    exact hrs (hM.eq_of_adj_left (hcrossM q hq r hr) (hcrossM q hq s hs))

  have hsplit (q : V) :
      Q.filter (G.Adj q)=(S.filter (G.Adj q))∪X q := by
    ext r
    simp only [X,mem_filter,mem_union,mem_sdiff]
    constructor
    · rintro ⟨hrQ,e⟩
      by_cases hrS : r∈S
      · exact Or.inl ⟨hrS,e⟩
      · exact Or.inr ⟨⟨hrQ,hrS⟩,e⟩
    · rintro (⟨hrS,e⟩|⟨⟨hrQ,_⟩,e⟩)
      · exact ⟨hSsub hrS,e⟩
      · exact ⟨hrQ,e⟩

  have hXlower (q : V) (hq : q∈S) : 5-S.card≤(X q).card := by
    have hdis : Disjoint (S.filter (G.Adj q)) (X q) := by
      apply disjoint_left.mpr
      intro r hr hs
      exact (mem_sdiff.mp (mem_filter.mp hs).1).2 (mem_filter.mp hr).1
    have hcount : (Q.filter (G.Adj q)).card=
        (S.filter (G.Adj q)).card+(X q).card := by
      rw [hsplit q,card_union_of_disjoint hdis]
    have hsub : S.filter (G.Adj q)⊆S.erase q := by
      intro r hr
      obtain ⟨hrS,e⟩ := mem_filter.mp hr
      have hne : r≠q := G.ne_of_adj e.symm
      exact mem_erase.mpr ⟨hne,hrS⟩
    have hinternal := card_le_card hsub
    rw [card_erase_of_mem hq] at hinternal
    have hdegree := hQdeg q (hSsub hq)
    have hpos : 0<S.card := card_pos.mpr hSne
    omega

  have hS4 : S.card=4 := by
    obtain ⟨q,hq⟩ := hSne
    have hl := hXlower q hq
    have hu := hXle q hq
    omega

  have hXnon (s : ↥S) : (X s).Nonempty := by
    have hl := hXlower s s.property
    rw [hS4] at hl
    exact Finset.card_pos.mp (by omega)

  let f : ↥S → V := fun s => Classical.choose (hXnon s)
  have hfExt (s : ↥S) : f s∈X s := Classical.choose_spec (hXnon s)
  have hfM (s : ↥S) : M.Adj s (f s) :=
    hcrossM s s.property (f s) (hfExt s)
  have hfInj : Function.Injective f := by
    intro s t hst
    apply Subtype.ext
    exact hM.eq_of_adj_right (hfM s) (hst ▸ hfM t)

  let R : Finset V := S.attach.image f
  have hRcard : R.card=S.card := by
    change (S.attach.image f).card=S.card
    rw [card_image_of_injective _ hfInj]
    simp
  have hRsub : R⊆Q\S := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
    exact (mem_filter.mp (hfExt s)).1
  have hRowner : ∀ r∈R, ∃ s∈S, M.Adj s r := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
    exact ⟨s,s.property,hfM s⟩

  obtain ⟨P,hPsub,hPcard,hPowner⟩ :=
    matching_partner_image M hM L Q hLcover hfull

  have hPS : Disjoint P S := by
    apply disjoint_left.mpr
    intro p hp hps
    obtain ⟨a,ha,hap⟩ := hPowner p hp
    let s : ↥S := ⟨p,hps⟩
    have heq : a=f s := hM.eq_of_adj_left hap.symm (hfM s)
    have hfsQ : f s∈Q := (mem_sdiff.mp (mem_filter.mp (hfExt s)).1).1
    exact (disjoint_left.mp hLQ) ha (heq.symm ▸ hfsQ)

  have hPR : Disjoint P R := by
    apply disjoint_left.mpr
    intro p hp hpr
    obtain ⟨a,ha,hap⟩ := hPowner p hp
    obtain ⟨s,hs,hsp⟩ := hRowner p hpr
    have heq : s=a := hM.eq_of_adj_left hsp.symm hap.symm
    exact (disjoint_left.mp hLQ) ha (heq ▸ hSsub hs)

  have hSR : Disjoint S R := by
    apply disjoint_left.mpr
    intro r hrS hrR
    exact (mem_sdiff.mp (hRsub hrR)).2 hrS

  have hdis : Disjoint (P∪S) R :=
    disjoint_union_left.mpr ⟨hPR,hSR⟩
  have hsub : P∪S∪R⊆Q :=
    union_subset (union_subset hPsub hSsub) (hRsub.trans sdiff_subset)
  have hcard : (P∪S∪R).card=P.card+S.card+R.card := by
    calc
      _ = (P∪S).card+R.card := card_union_of_disjoint hdis
      _ = P.card+S.card+R.card := by rw [card_union_of_disjoint hPS]
  have hP4 : k+1≤P.card := by omega
  have hR4 : R.card=4 := by rw [hRcard,hS4]
  have hbig := card_le_card hsub
  rw [hcard,hS4,hR4] at hbig
  omega


/-- Both odd full-high shore sizes; no legacy orbit certificates. -/
theorem retained_Q_connected (k : ℕ) (hk : k=2 ∨ k=3)
    (L Q : Finset V) (M : G.Subgraph) (hM : M.IsMatching)
    (hLcard : L.card=k+1) (hQcard : Q.card=2*k+3)
    (hLQ : Disjoint L Q) (hLcover : (↑L : Set V) ⊆ M.verts)
    (hfull : ∀ a∈L, ∀ q, G.Adj a q → q∈Q)
    (hQdeg : ∀ q∈Q, 4≤(Q.filter (G.Adj q)).card) :
    ((G.deleteEdges M.edgeSet).induce (↑Q : Set V)).Connected := by
  classical
  let H := G.deleteEdges M.edgeSet
  have hQnon : Q.Nonempty := card_pos.mp (by omega)
  letI : Nonempty ↥Q := ⟨⟨hQnon.choose,hQnon.choose_spec⟩⟩
  let HQ : SimpleGraph ↥Q := H.induce (↑Q : Set V)
  haveI : DecidableRel HQ.Adj := Classical.decRel _
  by_contra hconn
  have hpre : ¬HQ.Preconnected := by
    intro hp
    exact hconn ⟨hp⟩
  change ¬ (∀ u v, HQ.Reachable u v) at hpre
  push_neg at hpre
  obtain ⟨u,v,hnot⟩ := hpre
  let S : Finset ↥Q := univ.filter (fun z => HQ.Reachable u z)
  have huS : u∈S := by simp [S]
  have hvnotS : v∉S := by simpa [S] using hnot
  have hsum : S.card+(univ\S).card=Q.card := by
    have h := card_sdiff_add_card_eq_card (subset_univ S)
    have hU : (univ : Finset ↥Q).card=Q.card := by simp
    omega
  have hsmall : S.card≤4 ∨ (univ\S).card≤4 := by omega
  let T : Finset ↥Q := if S.card≤4 then S else univ\S
  have hTcard : T.card≤4 := by
    by_cases hs : S.card≤4
    · simpa [T,hs] using hs
    · have hh := hsmall.resolve_left hs
      simpa [T,hs] using hh
  have hTnon : T.Nonempty := by
    by_cases hs : S.card≤4
    · exact ⟨u,by simpa [T,hs] using huS⟩
    · have hv : v∈univ\S := mem_sdiff.mpr ⟨mem_univ _,hvnotS⟩
      exact ⟨v,by simpa [T,hs] using hv⟩
  have hTcut : ∀ s∈T, ∀ t∈univ\T, ¬HQ.Adj s t := by
    intro s hs t ht hadj
    by_cases hsmallS : S.card≤4
    · have hsS : s∈S := by simpa [T,hsmallS] using hs
      have htS : t∉S := by simpa [T,hsmallS] using (mem_sdiff.mp ht).2
      have hreach := (mem_filter.mp hsS).2
      exact htS (mem_filter.mpr ⟨mem_univ _,hreach.trans hadj.reachable⟩)
    · have hsS : s∉S := by
        have hsComp : s∈univ\S := by simpa [T,hsmallS] using hs
        exact (mem_sdiff.mp hsComp).2
      have htS : t∈S := by
        have htNotComp : t∉univ\S := by simpa [T,hsmallS] using (mem_sdiff.mp ht).2
        simpa using htNotComp
      have hreach := (mem_filter.mp htS).2
      exact hsS (mem_filter.mpr ⟨mem_univ _,hreach.trans hadj.symm.reachable⟩)

  let Sval : Finset V := T.image Subtype.val
  have hSvalsub : Sval⊆Q := by
    intro q hq
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hq
    exact s.property
  have hSvalnon : Sval.Nonempty := by
    obtain ⟨s,hs⟩ := hTnon
    exact ⟨s.val,mem_image.mpr ⟨s,hs,rfl⟩⟩
  have hSvalcard : Sval.card≤4 := by
    change (T.image Subtype.val).card≤4
    rw [card_image_of_injective _ Subtype.val_injective]
    simpa using hTcard
  have hSvalcut : ∀ q∈Sval, ∀ r∈Q\Sval, ¬H.Adj q r := by
    intro q hq r hr e
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hq
    let t : ↥Q := ⟨r,(mem_sdiff.mp hr).1⟩
    have ht : t∈univ\T := by
      apply mem_sdiff.mpr
      refine ⟨mem_univ _,?_⟩
      intro htT
      exact (mem_sdiff.mp hr).2 (mem_image.mpr ⟨t,htT,rfl⟩)
    have hadj : HQ.Adj s t := by simpa [HQ] using e
    exact hTcut s hs t ht hadj

  exact small_cut_impossible k hk L Q Sval M hM hLcard hLQ
    hLcover hfull hQcard hQdeg hSvalsub hSvalnon hSvalcard hSvalcut

end Main7A2.Lean2R143
#print axioms Main7A2.Lean2R143.retained_Q_connected

