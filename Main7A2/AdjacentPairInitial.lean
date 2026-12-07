import Main7A2.AdjacentPairLock

open Main7 Finset

namespace Main7A2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Start with the critical root x-a, restrict its actual colouring to the
triangle-deleted graph. Both parents miss the two colours previously on
x-b and a-b. The two colours are distinct by properness at b. -/
theorem triangle_initial_pair (hc : SevenCritical G) {x : V}
    (hx : G.degree x = 2) (L : TerminalLegs G x)
    (hab : G.Adj L.first L.second) :
    ∃ φ : ProperEdgeColouring (triangleCore G x L.first L.second) 7,
      ∃ p q, p ≠ q ∧ MissingPair φ L.first p q ∧ MissingPair φ L.second p q := by
  classical
  let a := L.first
  let b := L.second
  let F := FanRoot G x a
  let H := triangleCore G x a b
  have e₁ : G.Adj x a := L.e₁
  have e₂ : G.Adj x b := L.e₂
  have hab' : G.Adj a b := hab
  have e : F.Adj x b := fanRoot_spoke_iff.mpr ⟨e₂,L.distinct.symm⟩
  have f : F.Adj b a := fanRoot_adj_of_ne hab'.symm e₂.ne.symm L.distinct.symm
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e₁
  let p := φ.colour e
  let q := φ.colour f
  have hpq : p ≠ q := by
    change φ.colour e ≠ φ.colour f
    rw [φ.symmetric e]
    exact φ.proper e.symm f e₁.ne
  have hda := degree_two_parent_full hc hx e₁.symm
  have hcount := φ.degree_add_fanMissing e₁ a
  have hcard : (φ.retainedMissing univ a).card = 1 := by
    rw [hda] at hcount
    simp only [or_true, if_true] at hcount
    omega
  obtain ⟨c,hc'⟩ := Finset.card_pos.mp (show 0 < (φ.retainedMissing univ a).card by omega)
  have hca : φ.Missing a c := (Finset.mem_filter.mp hc').2
  have hpa : φ.Missing a p := by
    by_cases hcp : c = p
    · exact hcp ▸ hca
    · have hcx : φ.Missing x c := by
        intro w ew
        have hew := fanRoot_spoke_iff.mp ew
        rcases L.exhaustive w hew.1 with h | h
        · exact False.elim (hew.2 h)
        · have hwb : w = b := h
          subst w
          exact Ne.symm hcp
      exact False.elim (hc.no_seven_colour ⟨φ.restoreEdge c hcx hca⟩)
  have hHF : H ≤ F := by
    intro v w ew
    exact (fanRoot_adj_iff.mp (fanRoot_adj_iff.mp ew).1).1
  let ρ := φ.restrict hHF
  have hρpa : ρ.Missing a p := by
    intro w ew
    exact hpa (hHF ew)
  have hρpb : ρ.Missing b p := by
    intro w ew
    change φ.colour (hHF ew) ≠ φ.colour e
    rw [φ.symmetric e]
    apply φ.proper (hHF ew) e.symm
    intro he
    subst w
    exact (fanRoot_spoke_iff.mp ((fanRoot_adj_iff.mp ew).1).symm).2 rfl
  have hρqa : ρ.Missing a q := by
    intro w ew
    change φ.colour (hHF ew) ≠ φ.colour f
    rw [φ.symmetric f]
    apply φ.proper (hHF ew) f.symm
    exact (fanRoot_spoke_iff.mp ew).2
  have hρqb : ρ.Missing b q := by
    intro w ew
    change φ.colour (hHF ew) ≠ φ.colour f
    apply φ.proper (hHF ew) f
    intro he
    subst w
    exact (fanRoot_spoke_iff.mp ew.symm).2 rfl
  have hexact := triangle_common_pair_exact hc.no_seven_colour ρ
    (triangle_terminal_missing L rfl rfl ρ) hpq hρpa hρqa hρpb hρqb
  exact ⟨ρ,p,q,hpq,hexact.1,hexact.2⟩

end Main7A2
