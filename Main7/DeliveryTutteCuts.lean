import Main7.Critical
import Main7.FanAdjacency

open Classical
open Finset

namespace Main7

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- 真逐边临界使删根后两端仍由一条实际双色路相连。 -/
theorem SevenCritical.reachable_delete_edge (hG : SevenCritical G)
    {x y : V} (hxy : G.Adj x y) :
    (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).Reachable x y := by
  obtain ⟨φ⟩ := hG.edge_deletion_seven_colour hxy
  have missing_x : 0 < (φ.retainedMissing univ x).card := by
    have h := φ.degree_add_fanMissing hxy x
    simpa using (show 0 < (φ.retainedMissing univ x).card by
      simp at h
      have := hG.max_degree_le x
      omega)
  have missing_y : 0 < (φ.retainedMissing univ y).card := by
    have h := φ.degree_add_fanMissing hxy y
    simpa using (show 0 < (φ.retainedMissing univ y).card by
      simp at h
      have := hG.max_degree_le y
      omega)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp missing_x
  obtain ⟨b, hb⟩ := Finset.card_pos.mp missing_y
  have hma : φ.Missing x a := (Finset.mem_filter.mp ha).2
  have hmb : φ.Missing y b := (Finset.mem_filter.mp hb).2
  have hle : φ.twoColour a b ≤ G.deleteEdges ({s(x, y)} : Set (Sym2 V)) := by
    rintro v w ⟨he, _⟩
    exact he
  exact (φ.reachable_missing_of_uncolourable hG.no_seven_colour a b hma hmb).mono hle

omit [Fintype V] [DecidableRel G.Adj] in
private theorem reachable_has_cut_edge {G : SimpleGraph V} {x y : V} (R : Set V)
    (hxy : G.Reachable x y) (hx : x ∈ R) (hy : y ∉ R) :
    ∃ a ∈ R, ∃ b ∉ R, G.Adj a b := by
  by_contra! h
  obtain ⟨p⟩ := hxy
  have stay {u v : V} (w : G.Walk u v) (hu : u ∈ R) : v ∈ R := by
    induction w with
    | nil => exact hu
    | cons e _ ih =>
      apply ih
      by_contra hnot
      exact h _ hu _ hnot e
  exact hy (stay p hx)

/-- 真逐边七临界图的任意非空真岸至少有两条物理不同的跨岸边。 -/
theorem SevenCritical.exists_two_crossing_edges (hG : SevenCritical G) {R : Set V}
    (hR : R.Nonempty) (hproper : Rᶜ.Nonempty) :
    ∃ a ∈ R, ∃ b ∉ R, ∃ c ∈ R, ∃ d ∉ R,
      G.Adj a b ∧ G.Adj c d ∧ s(a,b) ≠ s(c,d) := by
  obtain ⟨x, hx⟩ := hR
  obtain ⟨y, hy⟩ := hproper
  obtain ⟨a, ha, b, hb, hab⟩ :=
    reachable_has_cut_edge R (hG.connected.preconnected x y) hx hy
  obtain ⟨c, hc, d, hd, hcd⟩ :=
    reachable_has_cut_edge R (hG.reachable_delete_edge hab) ha hb
  obtain ⟨hd', hne⟩ := SimpleGraph.deleteEdges_adj.mp hcd
  exact ⟨a, ha, b, hb, c, hc, d, hd, hab, hd',
    fun heq ↦ hne (Set.mem_singleton_iff.mpr heq.symm)⟩

end Main7
