import Main7.FanAdjacency

open Finset
open scoped BigOperators
open Main7 Main7.ProperEdgeColouring

namespace Main7A2.AuditParity

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {k : ℕ}

noncomputable def missingVertices (φ : ProperEdgeColouring H k) (c : Fin k) : Finset V := by
  classical
  exact univ.filter (fun v => φ.Missing v c)

@[simp] theorem mem_missingVertices (φ : ProperEdgeColouring H k) (c : Fin k) (v : V) :
    v ∈ missingVertices φ c ↔ φ.Missing v c := by
  classical
  simp [missingVertices]

/-- A single real colour class is a matching; its missing-vertex parity
is the order parity. No matching representation hypothesis is needed. -/
theorem missingVertices_parity (φ : ProperEdgeColouring H k) (c : Fin k) :
    (missingVertices φ c).card % 2 = Fintype.card V % 2 := by
  classical
  let R := φ.retainedGraph {c}
  have hd (v : V) : R.degree v = if φ.Missing v c then 0 else 1 := by
    have h := φ.degree_retained_add_missing {c} v
    change R.degree v + (φ.retainedMissing {c} v).card = ({c} : Finset (Fin k)).card at h
    by_cases hm : φ.Missing v c
    · have hM : φ.retainedMissing {c} v = {c} := by
        ext a
        by_cases ha : a = c
        · subst a
          simp [retainedMissing, hm]
        · simp [retainedMissing, ha]
      simp only [hM, card_singleton] at h
      rw [if_pos hm]
      omega
    · have hM : φ.retainedMissing {c} v = ∅ := by
        ext a
        by_cases ha : a = c
        · subst a
          simp [retainedMissing, hm]
        · simp [retainedMissing, ha]
      rw [hM, card_empty, card_singleton] at h
      rw [if_neg hm]
      omega
  have hs : (∑ v, R.degree v) = (univ.filter (fun v => ¬ φ.Missing v c)).card := by
    calc
      _ = ∑ v : V, (if ¬ φ.Missing v c then 1 else 0 : ℕ) := by
        apply sum_congr rfl
        intro v _
        rw [hd]
        split_ifs <;> simp_all
      _ = _ := by rw [← sum_filter]; simp
  have he := R.sum_degrees_eq_twice_card_edges
  rw [hs] at he
  have hc := card_filter_add_card_filter_not (s := (univ : Finset V))
    (p := fun v => φ.Missing v c)
  rw [card_univ] at hc
  change (missingVertices φ c).card + _ = _ at hc
  omega

noncomputable def palette (φ : ProperEdgeColouring H k) (v : V) : Finset (Fin k) :=
  φ.retainedMissing univ v

@[simp] theorem mem_palette (φ : ProperEdgeColouring H k) (v : V) (c : Fin k) :
    c ∈ palette φ v ↔ φ.Missing v c := by
  classical
  simp [palette, retainedMissing]

private theorem even_one_root (φ : ProperEdgeColouring H k) (r s u : V) (c : Fin k)
    (hr : φ.Missing r c) (hs : ¬ φ.Missing s c)
    (full : ∀ v, v ≠ r → v ≠ s → v ≠ u → ¬ φ.Missing v c)
    (he : Fintype.card V % 2 = 0) : φ.Missing u c := by
  classical
  by_contra hu
  have h : missingVertices φ c = {r} := by
    ext v
    simp only [mem_missingVertices, mem_singleton]
    constructor
    · intro hv
      by_contra hvr
      have hvs : v ≠ s := fun e => hs (e ▸ hv)
      have hvu : v ≠ u := fun e => hu (e ▸ hv)
      exact full v hvr hvs hvu hv
    · rintro rfl
      exact hr
  have hp := missingVertices_parity φ c
  rw [h, card_singleton, he] at hp
  omega

private theorem odd_one_root (φ : ProperEdgeColouring H k) (r s u w : V) (c : Fin k)
    (hru : r ≠ u) (hr : φ.Missing r c) (hs : ¬ φ.Missing s c)
    (hu : φ.Missing u c)
    (full : ∀ v, v ≠ r → v ≠ s → v ≠ u → v ≠ w → ¬ φ.Missing v c)
    (he : Fintype.card V % 2 = 1) : φ.Missing w c := by
  classical
  by_contra hw
  have h : missingVertices φ c = {r,u} := by
    ext v
    simp only [mem_missingVertices, mem_insert, mem_singleton]
    constructor
    · intro hv
      by_contra hn
      have hvr : v ≠ r := fun e => hn (.inl e)
      have hvu : v ≠ u := fun e => hn (.inr e)
      have hvs : v ≠ s := fun e => hs (e ▸ hv)
      have hvw : v ≠ w := fun e => hw (e ▸ hv)
      exact full v hvr hvs hvu hvw hv
    · rintro (rfl | rfl)
      · exact hr
      · exact hu
  have hp := missingVertices_parity φ c
  rw [h, he] at hp
  simp [hru] at hp

/-- Exact even terminal of A2, after the structural reduction. -/
theorem even_terminal (φ : ProperEdgeColouring H 7) (x y u : V)
    (hroot : Disjoint (palette φ x) (palette φ y))
    (hxy : (palette φ x).card + (palette φ y).card = 6)
    (hu : (palette φ u).card = 4)
    (full : ∀ v, v ≠ x → v ≠ y → v ≠ u → (palette φ v).card = 0)
    (he : Fintype.card V % 2 = 0) : False := by
  classical
  have hsub : palette φ x ∪ palette φ y ⊆ palette φ u := by
    intro c hc
    rw [mem_palette]
    have hf (v : V) (hx : v ≠ x) (hy : v ≠ y) (hz : v ≠ u) :
        ¬ φ.Missing v c := by
      intro hm
      have h := card_pos.mpr ⟨c, (mem_palette φ v c).2 hm⟩
      rw [full v hx hy hz] at h
      omega
    rcases mem_union.mp hc with hx | hy
    · exact even_one_root φ x y u c ((mem_palette φ x c).1 hx)
        (fun hm => (Finset.disjoint_left.mp hroot) hx ((mem_palette φ y c).2 hm)) hf he
    · exact even_one_root φ y x u c ((mem_palette φ y c).1 hy)
        (fun hm => (Finset.disjoint_left.mp hroot) ((mem_palette φ x c).2 hm) hy)
        (fun v a b d => hf v b a d) he
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hroot, hxy, hu] at hc
  omega

/-- Exact odd terminal: at least three of the other cubic's missing
colours are root colours, and parity would make all three missing at w. -/
theorem odd_terminal (φ : ProperEdgeColouring H 7) (x y u w : V)
    (hxu : x ≠ u) (hyu : y ≠ u)
    (hroot : Disjoint (palette φ x) (palette φ y))
    (hxy : (palette φ x).card + (palette φ y).card = 6)
    (hu : (palette φ u).card = 4) (hw : (palette φ w).card = 1)
    (full : ∀ v, v ≠ x → v ≠ y → v ≠ u → v ≠ w → (palette φ v).card = 0)
    (he : Fintype.card V % 2 = 1) : False := by
  classical
  let A := palette φ x ∪ palette φ y
  let B := palette φ u
  have hA : A.card = 6 := by dsimp [A]; rw [card_union_of_disjoint hroot, hxy]
  have hB : B.card = 4 := hu
  have hbound : (A ∪ B).card ≤ 7 := by
    simpa using card_le_card (subset_univ (A ∪ B))
  have hcount := card_union_add_card_inter A B
  have hsub : A ∩ B ⊆ palette φ w := by
    intro c hc
    obtain ⟨hcA,hcB⟩ := mem_inter.mp hc
    have hcU : φ.Missing u c := (mem_palette φ u c).1 hcB
    rw [mem_palette]
    have hf (v : V) (hx : v ≠ x) (hy : v ≠ y) (hz : v ≠ u) (hh : v ≠ w) :
        ¬ φ.Missing v c := by
      intro hm
      have h := card_pos.mpr ⟨c, (mem_palette φ v c).2 hm⟩
      rw [full v hx hy hz hh] at h
      omega
    rcases mem_union.mp hcA with hx | hy
    · exact odd_one_root φ x y u w c hxu ((mem_palette φ x c).1 hx)
        (fun hm => (Finset.disjoint_left.mp hroot) hx ((mem_palette φ y c).2 hm)) hcU hf he
    · exact odd_one_root φ y x u w c hyu ((mem_palette φ y c).1 hy)
        (fun hm => (Finset.disjoint_left.mp hroot) ((mem_palette φ x c).2 hm) hy)
        hcU (fun v a b d e => hf v b a d e) he
  have hsmall := card_le_card hsub
  rw [hw] at hsmall
  omega

variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem root_disjoint (hG : SevenCritical G) {x y : V}
    (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    Disjoint (palette φ x) (palette φ y) := by
  apply Finset.disjoint_left.mpr
  intro c hx hy
  exact hG.no_seven_colour ⟨φ.restoreEdge c ((mem_palette φ x c).1 hx)
    ((mem_palette φ y c).1 hy)⟩

private theorem palette_count (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hxy : G.Adj x y) (v : V) :
    G.degree v + (palette φ v).card = 7 + if v = x ∨ v = y then 1 else 0 :=
  φ.degree_add_fanMissing hxy v

/-- Graph-level even A2 terminal: two actual cubics and all remaining
vertices full. The root is an actual edge to a full vertex. -/
theorem pure_cubic_even (hG : SevenCritical G) {x y u : V}
    (hxy : G.Adj x y) (hxu : x ≠ u) (hyu : y ≠ u)
    (hx : G.degree x = 3) (hy : G.degree y = 7) (hu : G.degree u = 3)
    (full : ∀ v, v ≠ x → v ≠ u → G.degree v = 7)
    (he : Fintype.card V % 2 = 0) : False := by
  obtain ⟨φ⟩ := hG.edge_deletion_seven_colour hxy
  have hx' := palette_count φ hxy x
  have hy' := palette_count φ hxy y
  have hu' := palette_count φ hxy u
  simp [hx, hy, hu, hxu.symm, hyu.symm] at hx' hy' hu'
  apply even_terminal φ x y u (root_disjoint hG φ) (by omega) (by omega) _ he
  intro v hvx hvy hvu
  have h := palette_count φ hxy v
  rw [full v hvx hvu, if_neg (not_or.mpr ⟨hvx,hvy⟩)] at h
  omega

/-- Graph-level odd A2 terminal: two actual cubics, one six, rest full. -/
theorem pure_cubic_odd (hG : SevenCritical G) {x y u w : V}
    (hxy : G.Adj x y) (hxu : x ≠ u) (hyu : y ≠ u)
    (hxw : x ≠ w) (hyw : y ≠ w)
    (hx : G.degree x = 3) (hy : G.degree y = 7) (hu : G.degree u = 3)
    (hw : G.degree w = 6)
    (full : ∀ v, v ≠ x → v ≠ u → v ≠ w → G.degree v = 7)
    (he : Fintype.card V % 2 = 1) : False := by
  obtain ⟨φ⟩ := hG.edge_deletion_seven_colour hxy
  have hx' := palette_count φ hxy x
  have hy' := palette_count φ hxy y
  have hu' := palette_count φ hxy u
  have hw' := palette_count φ hxy w
  simp [hx, hy, hu, hw, hxu.symm, hyu.symm, hxw.symm, hyw.symm] at hx' hy' hu' hw'
  apply odd_terminal φ x y u w hxu hyu (root_disjoint hG φ) (by omega)
    (by omega) (by omega) _ he
  intro v hvx hvy hvu hvw
  have h := palette_count φ hxy v
  rw [full v hvx hvu hvw, if_neg (not_or.mpr ⟨hvx,hvy⟩)] at h
  omega

end Main7A2.AuditParity

#print axioms Main7A2.AuditParity.missingVertices_parity
#print axioms Main7A2.AuditParity.pure_cubic_even
#print axioms Main7A2.AuditParity.pure_cubic_odd
