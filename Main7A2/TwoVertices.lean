import Main7.FanAdjacency
import Main7.RigidPair
import Main7A2.Discharging

open Finset
open scoped BigOperators
open Main7

namespace Main7A2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A2 two_vertices.tex, opening: every parent of a degree-two vertex is full.
This uses the already proved Vizing adjacency lemma, not an external assumption. -/
theorem degree_two_parent_full (hc : SevenCritical G) {x a : V}
    (hx : G.degree x = 2) (ha : G.Adj a x) : G.degree a = 7 := by
  have h := hc.vizing_adjacency ha
  have hsub : ((G.neighborFinset a).filter (fun v ↦ G.degree v = 7 ∧ v ≠ x)) ⊆
      (G.neighborFinset a).erase x := by
    intro v hv
    obtain ⟨hv, _, hn⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_erase.mpr ⟨hn, hv⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (G.mem_neighborFinset a x |>.mpr ha),
    SimpleGraph.card_neighborFinset_eq_degree] at hcard
  have hmax := hc.max_degree_le a
  omega

/-- A2 opening: different degree-two terminals cannot share a parent. -/
theorem degree_two_unique_parent_terminal (hc : SevenCritical G) {x y a : V}
    (hx : G.degree x = 2) (hy : G.degree y = 2)
    (hax : G.Adj a x) (hay : G.Adj a y) : x = y := by
  by_contra hxy
  have h := hc.vizing_adjacency hax
  let N := G.neighborFinset a
  have hxN : x ∈ N := (G.mem_neighborFinset a x).mpr hax
  have hyN : y ∈ N := (G.mem_neighborFinset a y).mpr hay
  have hsub : (N.filter (fun v ↦ G.degree v = 7 ∧ v ≠ x)) ⊆
      (N.erase x).erase y := by
    intro v hv
    obtain ⟨hm, hd, hn⟩ := Finset.mem_filter.mp hv
    have hny : v ≠ y := by
      intro e
      rw [e, hy] at hd
      omega
    exact Finset.mem_erase.mpr ⟨hny, Finset.mem_erase.mpr ⟨hn, hm⟩⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun e => hxy e.symm, hyN⟩),
    Finset.card_erase_of_mem hxN] at hcard
  have hN : N.card = G.degree a := SimpleGraph.card_neighborFinset_eq_degree G a
  have hmax := hc.max_degree_le a
  change 8 ≤ G.degree x + (N.filter (fun v ↦ G.degree v = 7 ∧ v ≠ x)).card at h
  omega

/-- A2 donor count: the numerical consequences of the physical incidence
and total-charge inequalities. The incidence bounds must be proved upstream. -/
theorem donor_count_window (t nD q : ℕ) (ht : 0 < t)
    (hn : 6 ≤ nD) (hcharge : nD ≤ 2*t + 2)
    (hcap : 12*t ≤ 5*nD) (hfive : 12*t ≤ 4*nD + q) :
    2 ≤ t ∧ t ≤ 5 ∧ 4*t ≤ q + 8 ∧ nD - q ≤ 10 - 2*t := by
  omega

/-- If t=5, all twelve donors have five parent incidences.
This is the exact arithmetic equality case of the A2 donor ledger. -/
theorem donor_count_five (nD q : ℕ)
    (hq : q ≤ nD) (hn : nD ≤ 12) (hcap : 60 ≤ 4*nD + q) :
    nD = 12 ∧ q = 12 := by omega

variable {H : SimpleGraph V} {k : ℕ}

/-- A2 Equal leg sets and separation: universally equal missing sets cannot
occur at three distinct non-isolated, non-saturated terminals. All swaps
are actual complete components in the same graph. -/
theorem rigid_triple_impossible
    {Family : ProperEdgeColouring H k → Prop}
    (closed : ∀ {ψ}, Family ψ → ∀ a b root, Family (ψ.kempeSwap a b root))
    (φ : ProperEdgeColouring H k) (hφ : Family φ)
    {u v z : V} (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (eqv : ∀ ψ, Family ψ → ∀ c, ψ.Missing u c ↔ ψ.Missing v c)
    (eqz : ∀ ψ, Family ψ → ∀ c, ψ.Missing u c ↔ ψ.Missing z c)
    {a b : Fin k} (ha : ¬ φ.Missing u a) (hb : φ.Missing u b) : False := by
  have hv := φ.rigidPair_reachable closed hφ eqv ha hb
  have hz := φ.rigidPair_reachable closed hφ eqz ha hb
  have one (w : V) (hpa : ¬ φ.Missing w a) (hmb : φ.Missing w b) :
      ∃! y, (φ.twoColour a b).Adj w y := by
    obtain ⟨y, e, he⟩ := φ.exists_colour_of_not_missing hpa
    refine ⟨y, ⟨e, Or.inl he⟩, ?_⟩
    rintro w' ⟨e', he' | he'⟩
    · by_contra hn
      exact φ.proper e' e hn (he'.trans he.symm)
    · exact False.elim (hmb e' he')
  have hva : ¬ φ.Missing v a := fun h => ha ((eqv φ hφ a).2 h)
  have hza : ¬ φ.Missing z a := fun h => ha ((eqz φ hφ a).2 h)
  exact (φ.three_kempe_ends_separate huv huz hvz (one u ha hb)
    (one v hva ((eqv φ hφ b).1 hb)) (one z hza ((eqz φ hφ b).1 hb)) hv) hz

/-- A2 separation step: a rigid pair can be made disjoint in used colours
from any third terminal, while retaining every edge incident to that third
terminal. The palette-size condition is 2+2≤7 in the application. -/
theorem rigid_pair_separate_third
    {Family : ProperEdgeColouring H k → Prop}
    (closed : ∀ {ψ}, Family ψ → ∀ a b root, Family (ψ.kempeSwap a b root))
    (φ : ProperEdgeColouring H k) (hφ : Family φ)
    {u v z : V} (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (eqv : ∀ ψ, Family ψ → ∀ c, ψ.Missing u c ↔ ψ.Missing v c)
    (hsize : (φ.usedColours u).card + (φ.usedColours z).card ≤ k) :
    ∃ ψ : ProperEdgeColouring H k, Family ψ ∧
      (∀ w (e : H.Adj z w), ψ.colour e = φ.colour e) ∧
      Disjoint (ψ.usedColours u) (ψ.usedColours z) := by
  classical
  obtain ⟨ψ, hf, _, hkeep, hm⟩ :=
    φ.rigidPair_exists_avoiding_colours closed hφ eqv huv
      ({z} : Set V) (by simpa using huz) (by simpa using hvz)
      (φ.usedColours z) (by
        intro w hw c hp
        have e : w = z := by simpa using hw
        subst w
        exact (φ.mem_usedColours z c).2 hp) hsize
  have hk : ∀ w (e : H.Adj z w), ψ.colour e = φ.colour e :=
    fun w e => hkeep z (by simp) w e
  refine ⟨ψ, hf, hk, Finset.disjoint_left.mpr ?_⟩
  intro c hu hz
  have hc : c ∈ φ.usedColours z := by
    apply (φ.mem_usedColours z c).2
    intro h
    apply (ψ.mem_usedColours z c).1 hz
    intro w e he
    exact h e ((hk w e).symm.trans he)
  exact (ψ.mem_usedColours u c).1 hu (hm c hc).1

end Main7A2
