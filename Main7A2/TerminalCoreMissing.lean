import Main7A2.TerminalCore

open Main7 Finset

namespace Main7A2

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

noncomputable local instance : DecidableRel (terminalCore G).Adj := Classical.decRel _

theorem terminalCore_parent_degree (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    (hT : (twoSet G).card = 2)
    (hcharge : (donorSet G).card ≤ 2 * (twoSet G).card + 2)
    {a : V} (ha : a ∈ parentSet G) : (terminalCore G).degree a = 6 := by
  classical
  have he : (terminalCore G).neighborFinset a = donorSet G := by
    ext w
    rw [SimpleGraph.mem_neighborFinset,terminalCore_adj]
    have hn : a ∉ twoSet G := fun h => terminal_not_parent G hc h ha
    simp only [hn, not_false_eq_true, true_and]
    exact two_terminal_parent_neighbours G hc independent hT hcharge ha w
  rw [← SimpleGraph.card_neighborFinset_eq_degree,he]
  exact (two_terminal_saturated_donors G hc independent hT hcharge).1

theorem terminalCore_exact_missing
    (φ : ProperEdgeColouring (terminalCore G) 7)
    {a : V} (ha : (terminalCore G).degree a = 6)
    {p : Fin 7} (hp : φ.Missing a p) :
    ∀ q, φ.Missing a q ↔ q = p := by
  classical
  have hn := φ.degree_retained_add_missing univ a
  rw [ProperEdgeColouring.retainedGraph_univ,ha,Finset.card_univ,Fintype.card_fin] at hn
  have hcard : (φ.retainedMissing univ a).card = 1 := by omega
  have hmem : p ∈ φ.retainedMissing univ a :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
  have he : ({p} : Finset (Fin 7)) = φ.retainedMissing univ a :=
    Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem) (by simp [hcard])
  intro q
  have iffmem : q ∈ φ.retainedMissing univ a ↔ φ.Missing a q := by
    simp [ProperEdgeColouring.retainedMissing]
  rw [← iffmem,← he,Finset.mem_singleton]

theorem restricted_leg_colour_missing {x a z p : V}
    (hx : x ∈ twoSet G) (hz : z ∈ twoSet G)
    (φ : ProperEdgeColouring (FanRoot G x a) 7)
    (e : (FanRoot G x a).Adj p z) :
    (φ.restrict (terminalCore_le_root G hx)).Missing p (φ.colour e) := by
  intro w f
  change φ.colour (terminalCore_le_root G hx f) ≠ φ.colour e
  apply φ.proper _ _
  intro h
  subst w
  exact ((terminalCore_adj G).mp f).2.2 hz

end Main7A2
