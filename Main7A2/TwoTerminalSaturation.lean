import Main7A2.PhysicalDonorLedger

open Main7 Finset
open scoped BigOperators

namespace Main7A2

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- Saturation at t=2: every actual parent sees every actual donor. -/
theorem two_terminal_saturated_donors (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    (hT : (twoSet G).card = 2)
    (hcharge : (donorSet G).card ≤ 2 * (twoSet G).card + 2) :
    (donorSet G).card = 6 ∧
      ∀ p ∈ parentSet G, ∀ d ∈ donorSet G, G.Adj p d := by
  classical
  have ht : (twoSet G).Nonempty := Finset.card_pos.mp (by omega)
  have h6 := donorSet_card_ge_six G hc independent ht
  have hD : (donorSet G).card = 6 := by omega
  refine ⟨hD,?_⟩
  intro p hp d hd
  have hcard := parent_has_six_donors G hc independent hp
  have he : Main7.neighboursIn G (donorSet G) p =
      (((donorSet G).filter (G.Adj p)).card : ℤ) := by
    unfold Main7.neighboursIn
    rw [← Finset.sum_filter]
    simp
  rw [he] at hcard
  have heq : (donorSet G).filter (G.Adj p) = donorSet G :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hm : d ∈ (donorSet G).filter (G.Adj p) := heq.symm ▸ hd
  exact (Finset.mem_filter.mp hm).2

/-- All nonterminal neighbours of all parents coincide in the saturated
two-terminal branch, as actual vertices rather than a multiset. -/
theorem two_terminal_parent_neighbours (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    (hT : (twoSet G).card = 2)
    (hcharge : (donorSet G).card ≤ 2 * (twoSet G).card + 2)
    {p : V} (hp : p ∈ parentSet G) (v : V) :
    (G.Adj p v ∧ v ∉ twoSet G) ↔ v ∈ donorSet G := by
  have hs := (two_terminal_saturated_donors G hc independent hT hcharge).2
  constructor
  · rintro ⟨hpv,hv⟩
    exact (mem_donorSet G v).2 ⟨hv,
      fun h => independent p hp v h hpv,p,hp,hpv.symm⟩
  · intro hv
    exact ⟨hs p hp v hv,((mem_donorSet G v).1 hv).1⟩

end Main7A2
