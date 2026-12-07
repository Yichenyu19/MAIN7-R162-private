import Main7A2.FiveTerminalTwins

open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

noncomputable local instance : DecidableRel (terminalCore G).Adj := Classical.decRel _

theorem terminalCore_parent_missing_labels (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    (φ : ProperEdgeColouring (terminalCore G) 7) :
    ∃ χ : V → Fin 7, ∀ a ∈ parentSet G, ∀ q, φ.Missing a q ↔ q = χ a := by
  classical
  have h (a : V) (ha : a ∈ parentSet G) : ∃ p, φ.Missing a p := by
    have hn := φ.degree_retained_add_missing univ a
    rw [ProperEdgeColouring.retainedGraph_univ,
      terminalCore_parent_degree_general G hc independent ha,
      Finset.card_univ,Fintype.card_fin] at hn
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (φ.retainedMissing univ a).card by omega)
    exact ⟨p,(Finset.mem_filter.mp hp).2⟩
  let χ (a : V) : Fin 7 := if ha : a ∈ parentSet G then (h a ha).choose else 0
  refine ⟨χ,?_⟩
  intro a ha
  apply terminalCore_exact_missing G φ (terminalCore_parent_degree_general G hc independent ha)
  simpa only [χ,dif_pos ha] using (h a ha).choose_spec

theorem different_terminal_parents_ne (hc : SevenCritical G)
    {x y a b : V} (hx : G.degree x = 2) (hy : G.degree y = 2)
    (hxy : x ≠ y) (ha : G.Adj x a) (hb : G.Adj y b) : a ≠ b := by
  intro he
  subst b
  exact hxy (degree_two_unique_parent_terminal hc hx hy ha.symm hb.symm)

theorem root_restricted_labels (hc : SevenCritical G) {x : V}
    (hx : G.degree x = 2) (L : TerminalLegs G x)
    (ψ : ProperEdgeColouring (FanRoot G x L.first) 7)
    (χ : V → Fin 7)
    (hχ : ∀ a ∈ parentSet G, ∀ q,
      (ψ.restrict (terminalCore_le_root G ((mem_twoSet G x).2 hx))).Missing a q ↔ q = χ a) :
    χ L.first = χ L.second := by
  let e : (FanRoot G x L.first).Adj x L.second :=
    fanRoot_spoke_iff.mpr ⟨L.e₂,L.distinct.symm⟩
  have ha := (mem_parentSet G _).2 ⟨x,hx,L.e₁⟩
  have hb := (mem_parentSet G _).2 ⟨x,hx,L.e₂⟩
  have hxm := (mem_twoSet G x).2 hx
  have hma : (ψ.restrict (terminalCore_le_root G hxm)).Missing L.first (ψ.colour e) := by
    intro w f
    exact root_leg_colour_missing hc hx L ψ (terminalCore_le_root G hxm f)
  have hmb : (ψ.restrict (terminalCore_le_root G hxm)).Missing L.second (ψ.colour e) := by
    rw [ψ.symmetric e]
    exact restricted_leg_colour_missing G hxm hxm ψ e.symm
  exact ((hχ _ ha _).1 hma).symm.trans ((hχ _ hb _).1 hmb)

/-- In a common rooted table, the missing labels of the two parents of
a nonroot terminal are precisely the two leg colours of that terminal. -/
theorem other_restricted_labels (hc : SevenCritical G) {x z : V}
    (hx : G.degree x = 2) (hz : G.degree z = 2) (hzx : z ≠ x)
    (L : TerminalLegs G x) (C : TerminalLegs G z)
    (ψ : ProperEdgeColouring (FanRoot G x L.first) 7)
    (χ : V → Fin 7)
    (hχ : ∀ a ∈ parentSet G, ∀ q,
      (ψ.restrict (terminalCore_le_root G ((mem_twoSet G x).2 hx))).Missing a q ↔ q = χ a) :
    let U := otherRootLegs G hc hx hz hzx L.e₁ C
    χ C.first = U.selected ψ ∧ χ C.second = U.other ψ := by
  let U := otherRootLegs G hc hx hz hzx L.e₁ C
  have hxm := (mem_twoSet G x).2 hx
  have hzm := (mem_twoSet G z).2 hz
  have ha := (mem_parentSet G _).2 ⟨z,hz,C.e₁⟩
  have hb := (mem_parentSet G _).2 ⟨z,hz,C.e₂⟩
  constructor
  · symm
    apply (hχ _ ha _).1
    change (ψ.restrict (terminalCore_le_root G hxm)).Missing C.first (ψ.colour U.e₁)
    rw [ψ.symmetric U.e₁]
    exact restricted_leg_colour_missing G hxm hzm ψ U.e₁.symm
  · symm
    apply (hχ _ hb _).1
    change (ψ.restrict (terminalCore_le_root G hxm)).Missing C.second (ψ.colour U.e₂)
    rw [ψ.symmetric U.e₂]
    exact restricted_leg_colour_missing G hxm hzm ψ U.e₂.symm

theorem other_labels_distinct (hc : SevenCritical G) {x z : V}
    (hx : G.degree x = 2) (hz : G.degree z = 2) (hzx : z ≠ x)
    (L : TerminalLegs G x) (C : TerminalLegs G z)
    (ψ : ProperEdgeColouring (FanRoot G x L.first) 7)
    (χ : V → Fin 7)
    (hχ : ∀ a ∈ parentSet G, ∀ q,
      (ψ.restrict (terminalCore_le_root G ((mem_twoSet G x).2 hx))).Missing a q ↔ q = χ a) :
    χ C.first ≠ χ C.second := by
  obtain ⟨ha,hb⟩ := other_restricted_labels G hc hx hz hzx L C ψ χ hχ
  rw [ha,hb]
  exact (otherRootLegs G hc hx hz hzx L.e₁ C).selected_ne_other ψ

theorem rigid_labels_eq (hc : SevenCritical G) {x u v : V}
    (hx : G.degree x = 2) (hu : G.degree u = 2) (hv : G.degree v = 2)
    (hux : u ≠ x) (hvx : v ≠ x)
    (L : TerminalLegs G x) (U : TerminalLegs G u) (W : TerminalLegs G v)
    (hr : RigidAt G x L.first u v)
    (ψ : ProperEdgeColouring (FanRoot G x L.first) 7)
    (χ : V → Fin 7)
    (hχ : ∀ a ∈ parentSet G, ∀ q,
      (ψ.restrict (terminalCore_le_root G ((mem_twoSet G x).2 hx))).Missing a q ↔ q = χ a) :
    (χ W.first = χ U.first ∧ χ W.second = χ U.second) ∨
      (χ W.first = χ U.second ∧ χ W.second = χ U.first) := by
  let U' := otherRootLegs G hc hx hu hux L.e₁ U
  let W' := otherRootLegs G hc hx hv hvx L.e₁ W
  obtain ⟨ha,hb⟩ := other_restricted_labels G hc hx hu hux L U ψ χ hχ
  obtain ⟨hc',hd⟩ := other_restricted_labels G hc hx hv hvx L W ψ χ hχ
  rw [ha,hb,hc',hd]
  change (W'.selected ψ = U'.selected ψ ∧ W'.other ψ = U'.other ψ) ∨
    (W'.selected ψ = U'.other ψ ∧ W'.other ψ = U'.selected ψ)
  have he (q : Fin 7) := hr ψ q
  have h1 := he (W'.selected ψ)
  have h2 := he (W'.other ψ)
  rw [U'.missing_iff,W'.missing_iff] at h1 h2
  have h3 := W'.selected_ne_other ψ
  grind

end Main7A2
