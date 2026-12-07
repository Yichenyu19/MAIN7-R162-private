import Main7A2.TerminalCoreMissing

open Main7 Finset

namespace Main7A2

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- A2's initial colour table: restrict a true root colouring to the
graph with all terminal legs deleted. -/
theorem two_terminal_initial_colours (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    (hT : (twoSet G).card = 2)
    (hcharge : (donorSet G).card ≤ 2 * (twoSet G).card + 2)
    {x z : V} (hx : G.degree x = 2) (hz : G.degree z = 2) (hxz : x ≠ z)
    (L : TerminalLegs G x) (C : TerminalLegs G z) :
    ∃ φ : ProperEdgeColouring (terminalCore G) 7, ∃ p r s : Fin 7,
      (∀ q, φ.Missing L.first q ↔ q = p) ∧
      (∀ q, φ.Missing L.second q ↔ q = p) ∧
      (∀ q, φ.Missing C.first q ↔ q = r) ∧
      (∀ q, φ.Missing C.second q ↔ q = s) ∧ r ≠ s := by
  classical
  let a := L.first
  let b := L.second
  let c := C.first
  let d := C.second
  have hxm := (mem_twoSet G x).2 hx
  have hzm := (mem_twoSet G z).2 hz
  have ha := (mem_parentSet G a).2 ⟨x,hx,L.e₁⟩
  have hb := (mem_parentSet G b).2 ⟨x,hx,L.e₂⟩
  have hcc := (mem_parentSet G c).2 ⟨z,hz,C.e₁⟩
  have hdd := (mem_parentSet G d).2 ⟨z,hz,C.e₂⟩
  have hza : z ≠ a := fun e => terminal_not_parent G hc hzm (e.symm ▸ ha)
  have e : (FanRoot G x a).Adj x b :=
    fanRoot_spoke_iff.mpr ⟨L.e₂,L.distinct.symm⟩
  have f : (FanRoot G x a).Adj z c :=
    fanRoot_adj_of_ne C.e₁ hxz.symm hza
  have g : (FanRoot G x a).Adj z d :=
    fanRoot_adj_of_ne C.e₂ hxz.symm hza
  obtain ⟨ψ⟩ := hc.edge_deletion_seven_colour L.e₁
  let p := ψ.colour e
  let r := ψ.colour f
  let s := ψ.colour g
  have hrs : r ≠ s := ψ.proper f g C.distinct
  have hcount := ψ.degree_add_fanMissing L.e₁ a
  have hcard : (ψ.retainedMissing univ a).card = 1 := by
    have he : a = x ∨ a = L.first := Or.inr rfl
    rw [parent_degree G hc ha, if_pos he] at hcount
    omega
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (ψ.retainedMissing univ a).card by omega)
  have hqa : ψ.Missing a q := (Finset.mem_filter.mp hq).2
  have hpa : ψ.Missing a p := by
    by_cases hqp : q = p
    · exact hqp ▸ hqa
    · have hqx : ψ.Missing x q := by
        intro w ew
        have hw := fanRoot_spoke_iff.mp ew
        rcases L.exhaustive w hw.1 with he | he
        · exact False.elim (hw.2 he)
        · have hwb : w = b := he
          subst w
          exact Ne.symm hqp
      exact False.elim (hc.no_seven_colour ⟨ψ.restoreEdge q hqx hqa⟩)
  let φ := ψ.restrict (terminalCore_le_root G hxm)
  have hap : φ.Missing a p := by
    intro w he
    exact hpa (terminalCore_le_root G hxm he)
  have hbp : φ.Missing b p := by
    rw [show p = ψ.colour e.symm from ψ.symmetric e]
    exact restricted_leg_colour_missing G hxm hxm ψ e.symm
  have hcr : φ.Missing c r := by
    rw [show r = ψ.colour f.symm from ψ.symmetric f]
    exact restricted_leg_colour_missing G hxm hzm ψ f.symm
  have hds : φ.Missing d s := by
    rw [show s = ψ.colour g.symm from ψ.symmetric g]
    exact restricted_leg_colour_missing G hxm hzm ψ g.symm
  exact ⟨φ,p,r,s,
    terminalCore_exact_missing G φ (terminalCore_parent_degree G hc independent hT hcharge ha) hap,
    terminalCore_exact_missing G φ (terminalCore_parent_degree G hc independent hT hcharge hb) hbp,
    terminalCore_exact_missing G φ (terminalCore_parent_degree G hc independent hT hcharge hcc) hcr,
    terminalCore_exact_missing G φ (terminalCore_parent_degree G hc independent hT hcharge hdd) hds,hrs⟩

end Main7A2
