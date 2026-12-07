import Main7A2.R61CSixOneExactSupports
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.RowOrientation
variable {I C : Type*} [Fintype I] [DecidableEq I] [DecidableEq C]

/-- Orient the shared rows with one private colour on each side.
Equal private colours are handled directly; unequal private colours
are one auxiliary row whose orientation fixes the global direction.
The frequency bound counts both physical private occurrences. -/
theorem r61c_orient_two_private (L : I → Finset C)
    (hrow : ∀ i, (L i).card = 2) (p q : C)
    (hfreq : ∀ c, (occurs L c).card + (if c = p then 1 else 0) +
      (if c = q then 1 else 0) ≤ 2) :
    ∃ a b : I → C, Function.Injective a ∧ Function.Injective b ∧
      (∀ i, L i = {a i,b i} ∧ a i ≠ b i) ∧
      (∀ i, a i ≠ p ∧ b i ≠ q) := by
  classical
  by_cases hpq : p = q
  · subst q
    have hcap (c : C) : (occurs L c).card ≤ 2 := by have := hfreq c; omega
    obtain ⟨a,b,ha,hb,hr⟩ := orient_two_rows L hrow hcap
    have h0 : (occurs L p).card = 0 := by simpa using hfreq p
    have hn (i : I) : p ∉ L i := by
      intro h
      have hh : i ∈ occurs L p := mem_filter.mpr ⟨mem_univ _,h⟩
      rw [card_eq_zero.mp h0] at hh
      simp at hh
    refine ⟨a,b,ha,hb,hr,?_⟩
    intro i
    have hh := hn i
    rw [(hr i).1] at hh
    simpa [eq_comm] using hh
  let K : Option I → Finset C := fun i => match i with
    | none => {p,q}
    | some j => L j
  have hk (i : Option I) : (K i).card = 2 := by
    cases i with
    | none => exact card_pair hpq
    | some j => exact hrow j
  let e : I ↪ Option I := ⟨some,fun _ _ h => Option.some.inj h⟩
  have hf (c : C) : (occurs K c).card ≤ 2 := by
    let S : Finset (Option I) := (occurs L c).map e
    let T : Finset (Option I) := if c = p ∨ c = q then {none} else ∅
    have hsub : occurs K c ⊆ S ∪ T := by
      intro i hi
      have h := (mem_filter.mp hi).2
      cases i with
      | none =>
        change c ∈ ({p,q}:Finset C) at h
        have hh : c = p ∨ c = q := by simpa using h
        exact mem_union_right _ (by simp [T,hh])
      | some j =>
        apply mem_union_left
        apply mem_map.mpr
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    have hh := card_le_card hsub
    have hu := card_union_le S T
    have hs : S.card = (occurs L c).card := card_map e
    have ht : T.card ≤ (if c = p then 1 else 0) + (if c = q then 1 else 0) := by
      by_cases h1 : c = p <;> by_cases h2 : c = q <;> simp [T,h1,h2]
    have h := hfreq c
    omega
  obtain ⟨a,b,ha,hb,hr⟩ := orient_two_rows K hk hf
  have hn : a none = p ∨ a none = q := by
    have h : a none ∈ K none := by rw [(hr none).1]; simp
    simpa [K] using h
  rcases hn with h | h
  · have hbq : b none = q := by
      have hh : b none ∈ K none := by rw [(hr none).1]; simp
      have h' : b none = p ∨ b none = q := by simpa [K] using hh
      exact h'.resolve_left (fun he => (hr none).2 (h.trans he.symm))
    refine ⟨fun i => a (some i),fun i => b (some i),?_,?_,?_,?_⟩
    · intro i j hij
      exact Option.some.inj (ha hij)
    · intro i j hij
      exact Option.some.inj (hb hij)
    · exact fun i => hr (some i)
    · intro i
      constructor
      · intro he
        have hh : some i = (none : Option I) := ha (he.trans h.symm)
        cases hh
      · intro he
        have hh : some i = (none : Option I) := hb (he.trans hbq.symm)
        cases hh
  · have hbp : b none = p := by
      have hh : b none ∈ K none := by rw [(hr none).1]; simp
      have h' : b none = p ∨ b none = q := by simpa [K] using hh
      exact h'.resolve_right (fun he => (hr none).2 (h.trans he.symm))
    refine ⟨fun i => b (some i),fun i => a (some i),?_,?_,?_,?_⟩
    · intro i j hij
      exact Option.some.inj (hb hij)
    · intro i j hij
      exact Option.some.inj (ha hij)
    · intro i
      exact ⟨(hr (some i)).1.trans (by rw [pair_comm]),(hr (some i)).2.symm⟩
    · intro i
      constructor
      · intro he
        have hh : some i = (none : Option I) := hb (he.trans hbp.symm)
        cases hh
      · intro he
        have hh : some i = (none : Option I) := ha (he.trans h.symm)
        cases hh

end Main7A2.RowOrientation
#print axioms Main7A2.RowOrientation.r61c_orient_two_private
