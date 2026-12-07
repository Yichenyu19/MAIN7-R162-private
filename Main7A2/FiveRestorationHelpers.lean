import Main7A2.TerminalRootLabels
import Main7A2.FiveParentBalanceAssignment

open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

theorem exists_legs_of_degree_two {x : V} (hx : G.degree x = 2) :
    Nonempty (TerminalLegs G x) := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp
    (show 0 < (G.neighborFinset x).card by
      rw [SimpleGraph.card_neighborFinset_eq_degree,hx]; decide)
  exact ⟨legsOfTwo G hx ((G.mem_neighborFinset x a).1 ha)⟩

/-- Orient the two actual legs in each rigid pair to match their labels,
with the first label different from the root label. -/
theorem orient_rigid_legs {x y : V} (I : TerminalLegs G x) (J : TerminalLegs G y)
    (χ : V → Fin 7) (p : Fin 7) (hi : χ I.first ≠ χ I.second)
    (hm : (χ J.first = χ I.first ∧ χ J.second = χ I.second) ∨
      (χ J.first = χ I.second ∧ χ J.second = χ I.first)) :
    ∃ U : TerminalLegs G x, ∃ W : TerminalLegs G y,
      χ U.first ≠ p ∧ χ U.first ≠ χ U.second ∧
      χ W.first = χ U.first ∧ χ W.second = χ U.second := by
  by_cases h : χ I.first = p
  · have h' : χ I.second ≠ p := fun e => hi (h.trans e.symm)
    rcases hm with m | m
    · exact ⟨I.flip,J.flip,h',hi.symm,m.2,m.1⟩
    · exact ⟨I.flip,J,h',hi.symm,m.1,m.2⟩
  · rcases hm with m | m
    · exact ⟨I,J,h,hi,m.1,m.2⟩
    · exact ⟨I,J.flip,h,hi,m.2,m.1⟩

theorem fresh_of_five_labels (p r s t u : Fin 7) :
    ∃ q : Fin 7, q ≠ p ∧ q ≠ r ∧ q ≠ s ∧ q ≠ t ∧ q ≠ u := by
  classical
  have h1 := Finset.card_insert_le t ({u} : Finset (Fin 7))
  have h2 := Finset.card_insert_le s ({t,u} : Finset (Fin 7))
  have h3 := Finset.card_insert_le r ({s,t,u} : Finset (Fin 7))
  have h4 := Finset.card_insert_le p ({r,s,t,u} : Finset (Fin 7))
  have h5 : ({u} : Finset (Fin 7)).card = 1 := Finset.card_singleton u
  obtain ⟨q,_,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({p,r,s,t,u} : Finset (Fin 7)).card < (univ : Finset (Fin 7)).card by
      rw [Finset.card_univ,Fintype.card_fin]
      omega)
  exact ⟨q,fun h => hn (by simp [h]),fun h => hn (by simp [h]),
    fun h => hn (by simp [h]),fun h => hn (by simp [h]),fun h => hn (by simp [h])⟩

/-- Restoration from a missing-label assignment on actual terminal legs. -/
theorem restore_from_leg_assignments (hc : SevenCritical G)
    (φ : ProperEdgeColouring (terminalCore G) 7) (χ : V → Fin 7)
    (h : ∀ x ∈ twoSet G, ∃ L : TerminalLegs G x,
      φ.Missing L.first (χ L.first) ∧ φ.Missing L.second (χ L.second) ∧
      χ L.first ≠ χ L.second) : HasKColouring G 7 := by
  apply restore_all_terminal_legs G hc φ χ
  · intro p hp
    obtain ⟨x,hx,e⟩ := (mem_parentSet G p).1 hp
    obtain ⟨L,ha,hb,_⟩ := h x ((mem_twoSet G x).2 hx)
    rcases L.exhaustive p e with he | he
    · simpa only [he] using ha
    · simpa only [he] using hb
  · intro x a b hx ea eb hab
    obtain ⟨L,_,_,hne⟩ := h x hx
    rcases L.exhaustive a ea with ha | ha <;> rcases L.exhaustive b eb with hb | hb
    · exact False.elim (hab (ha.trans hb.symm))
    · simpa only [ha,hb] using hne
    · simpa only [ha,hb] using hne.symm
    · exact False.elim (hab (ha.trans hb.symm))

end Main7A2
