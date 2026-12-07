import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Main7.DeliveryBridgeD5
open Finset Main7
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.Lean0R149
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} [DecidableRel H.Adj]

/-- A simple graph on nine vertices with minimum degree at least four
is connected: each component would otherwise have at least five vertices. -/
theorem induced_nine_core_connected (Q : Finset V) (hQ : Q.card=9)
    (hmin : ∀ q∈Q, 4≤(Q.filter (H.Adj q)).card) :
    (H.induce (↑Q : Set V)).Connected := by
  classical
  let K : SimpleGraph ↥(↑Q : Set V) := H.induce (↑Q : Set V)
  letI : DecidableRel K.Adj := Classical.decRel _
  obtain ⟨q0,hq0⟩ := card_pos.mp (show 0<Q.card by omega)
  let q₀ : ↥(↑Q : Set V) := ⟨q0,hq0⟩
  by_contra hconn
  have hnotroot : ¬∀ z, K.Reachable q₀ z := by
    intro hroot
    exact hconn ((SimpleGraph.connected_iff_exists_forall_reachable K).2 ⟨q₀,hroot⟩)
  push_neg at hnotroot
  obtain ⟨v,hnot⟩ := hnotroot
  let S : Finset ↥(↑Q : Set V) := univ.filter (fun z => K.Reachable q₀ z)
  let T : Finset ↥(↑Q : Set V) := univ \ S
  have huS : q₀∈S := by simp [S]
  have hvT : v∈T := by
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,?_⟩
    simpa [S] using hnot
  have hsum : S.card+T.card=9 := by
    have h := card_sdiff_add_card_eq_card (subset_univ S)
    have hU : Q.attach.card=9 := by simpa using hQ
    change (Q.attach \ S).card + S.card = Q.attach.card at h
    rw [hU] at h
    dsimp [T]
    omega
  have hcut : ∀ s∈S, ∀ t∈T, ¬K.Adj s t := by
    intro s hs t ht hadj
    have hreach := (mem_filter.mp hs).2
    have hreach' : K.Reachable q₀ t := hreach.trans hadj.reachable
    exact (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨mem_univ _,hreach'⟩)
  have hSbound : S.card≥5 := by
    have hsub : K.neighborFinset q₀ ⊆ S.erase q₀ := by
      intro t ht
      have he : K.Adj q₀ t := (K.mem_neighborFinset q₀ t).1 ht
      have hne : t≠q₀ := by
        intro h
        exact (K.ne_of_adj he) h.symm
      have htS : t∈S := by
        by_contra hnotS
        have htT : t∈T := mem_sdiff.mpr ⟨mem_univ _,hnotS⟩
        exact hcut q₀ huS t htT he
      exact mem_erase.mpr ⟨hne,htS⟩
    have hdeg : 4≤K.degree q₀ := by
      rw [← K.card_neighborFinset_eq_degree]
      have hcard : (K.neighborFinset q₀).card=(Q.filter (H.Adj (q₀:V))).card := by
        refine card_bij (s := K.neighborFinset q₀) (t := Q.filter (H.Adj (q₀:V))) (fun z hz => (z:V)) ?_ ?_ ?_
        · intro z hz
          have he : K.Adj q₀ z := (K.mem_neighborFinset q₀ z).1 hz
          exact mem_filter.mpr ⟨z.property,by simpa [K] using he⟩
        · intro z hz w hw h
          exact Subtype.ext h
        · intro q hq
          obtain ⟨hqQ,he⟩ := mem_filter.mp hq
          let z : ↥(↑Q : Set V) := ⟨q,hqQ⟩
          have he' : K.Adj q₀ z := by simpa [K] using he
          exact ⟨z,(K.mem_neighborFinset q₀ z).mpr he',rfl⟩
      rw [hcard]
      exact hmin (q₀:V) q₀.property
    have hdegCard : 4≤(K.neighborFinset q₀).card := by
      rw [K.card_neighborFinset_eq_degree]
      exact hdeg
    have hle := card_le_card hsub
    rw [card_erase_of_mem huS] at hle
    omega
  have hTbound : T.card≥5 := by
    have hsub : K.neighborFinset v ⊆ T.erase v := by
      intro t ht
      have he : K.Adj v t := (K.mem_neighborFinset v t).1 ht
      have hne : t≠v := by
        intro h
        exact (K.ne_of_adj he) h.symm
      have htT : t∈T := by
        by_contra hnotT
        have htS : t∈S := by
          have htU : t∈(univ:Finset ↥(↑Q:Set V)) := mem_univ _
          have : t∈S ∨ t∈T := by
            by_cases h : t∈S
            · exact Or.inl h
            · exact Or.inr (mem_sdiff.mpr ⟨htU,h⟩)
          exact this.resolve_right hnotT
        have hcross := hcut t htS v hvT
        exact hcross he.symm
      exact mem_erase.mpr ⟨hne,htT⟩
    have hdeg : 4≤K.degree v := by
      rw [← K.card_neighborFinset_eq_degree]
      have hcard : (K.neighborFinset v).card=(Q.filter (H.Adj (v:V))).card := by
        refine card_bij (s := K.neighborFinset v) (t := Q.filter (H.Adj (v:V))) (fun z hz => (z:V)) ?_ ?_ ?_
        · intro z hz
          have he : K.Adj v z := (K.mem_neighborFinset v z).1 hz
          exact mem_filter.mpr ⟨z.property,by simpa [K] using he⟩
        · intro z hz w hw h
          exact Subtype.ext h
        · intro q hq
          obtain ⟨hqQ,he⟩ := mem_filter.mp hq
          let z : ↥(↑Q : Set V) := ⟨q,hqQ⟩
          have he' : K.Adj v z := by simpa [K] using he
          exact ⟨z,(K.mem_neighborFinset v z).mpr he',rfl⟩
      rw [hcard]
      exact hmin (v:V) v.property
    have hdegCard : 4≤(K.neighborFinset v).card := by
      rw [K.card_neighborFinset_eq_degree]
      exact hdeg
    have hle := card_le_card hsub
    rw [card_erase_of_mem hvT] at hle
    omega
  omega

end Main7A2.Lean0R149
#print axioms Main7A2.Lean0R149.induced_nine_core_connected
