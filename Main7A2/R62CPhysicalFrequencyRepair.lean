import Main7A2.R61CPrivateRestore
import Main7A2.AuditR84R66PaletteBoundaryClosed

open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}

 /-- The complete physical Kempe component repairs the sole
triple-frequency colour. Every tracked row presents the fresh colour,
so at most two tracked endpoints can acquire it. -/
theorem r62c_repair_physical_frequency {Y : Finset V}
    (φ : ProperEdgeColouring H 7) (L : ↥Y → Finset (Fin 7))
    (hmiss : ∀ (i : ↥Y) c, c ∈ L i → φ.Missing (i : V) c)
    {β m : Fin 7} (hne : β ≠ m)
    (hβ : (RowOrientation.occurs L β).card ≤ 3)
    (hfreq : ∀ c, c ≠ β → (RowOrientation.occurs L c).card ≤ 2)
    (hm : ∀ (i : ↥Y), ¬ φ.Missing (i : V) m)
    (q : ↥Y) (hq : β ∈ L q) :
    ∃ (ψ : ProperEdgeColouring H 7) (K : ↥Y → Finset (Fin 7)),
      (∀ i, (K i).card = (L i).card) ∧
      (∀ (i : ↥Y) c, c ∈ K i → ψ.Missing (i : V) c) ∧
      ∀ c, (RowOrientation.occurs K c).card ≤ 2 := by
  classical
  let A : Finset ↥Y := univ.filter (fun i => β ∈ L i ∧ (φ.twoColour β m).Reachable (q : V) (i : V))
  have hqA : q ∈ A := mem_filter.mpr ⟨mem_univ _,hq,SimpleGraph.Reachable.rfl⟩
  have endpoint (i : ↥Y) (hi : i ∈ A) : ∃! w, (φ.twoColour β m).Adj (i : V) w :=
    NearOrbit.endpoint_of_missing_present φ (hmiss i β (mem_filter.mp hi).2.1) (hm i)
  have hA : A.card ≤ 2 := by
    have hh : (A.erase q).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      by_contra hij
      have hi' := (mem_erase.mp hi)
      have hj' := (mem_erase.mp hj)
      exact φ.three_kempe_ends_separate
        (fun h => hi'.1 (Subtype.ext h.symm))
        (fun h => hj'.1 (Subtype.ext h.symm))
        (fun h => hij (Subtype.ext h))
        (endpoint q hqA) (endpoint i hi'.2) (endpoint j hj'.2)
        (mem_filter.mp hi'.2).2.2 (mem_filter.mp hj'.2).2.2
    have hh' := card_erase_add_one hqA
    omega
  let ψ := φ.kempeSwap β m (q : V)
  let K (i : ↥Y) := if i ∈ A then insert m ((L i).erase β) else L i
  have hmL (i : ↥Y) : m ∉ L i := fun h => hm i (hmiss i m h)
  have hK (i : ↥Y) : (K i).card = (L i).card := by
    by_cases hi : i ∈ A
    · change (if i ∈ A then insert m ((L i).erase β) else L i).card = (L i).card
      rw [if_pos hi]
      rw [card_insert_of_notMem (fun h => hmL i (mem_erase.mp h).2),card_erase_of_mem (mem_filter.mp hi).2.1]
      have hp := card_pos.mpr (show (L i).Nonempty from ⟨β,(mem_filter.mp hi).2.1⟩)
      omega
    · simp [K,hi]
  have hKmiss (i : ↥Y) (c : Fin 7) (hc : c ∈ K i) : ψ.Missing (i : V) c := by
    by_cases hi : i ∈ A
    · have hh : c ∈ insert m ((L i).erase β) := by simpa [K,hi] using hc
      rcases mem_insert.mp hh with he | he
      · subst c
        exact (φ.missing_kempeSwap β m m (q : V) (i : V) (mem_filter.mp hi).2.2).2
          (by rw [Equiv.swap_apply_right]; exact hmiss i β (mem_filter.mp hi).2.1)
      · have hne' := (mem_erase.mp he).1
        have hm' : c ≠ m := fun h => hmL i (h ▸ (mem_erase.mp he).2)
        exact missing_swap_fixed_colour φ β m c (q : V) (i : V) hne' hm' (hmiss i c (mem_erase.mp he).2)
    · have hh : c ∈ L i := by simpa [K,hi] using hc
      by_cases hcβ : c = β
      · subst c
        have hsep : ¬ (φ.twoColour β m).Reachable (q : V) (i : V) := fun hr =>
          hi (mem_filter.mpr ⟨mem_univ _,hh,hr⟩)
        exact (φ.missing_kempeSwap_of_not_reachable β m β (q : V) (i : V) hsep).2 (hmiss i β hh)
      · exact missing_swap_fixed_colour φ β m c (q : V) (i : V) hcβ
          (fun h => hmL i (h ▸ hh)) (hmiss i c hh)
  refine ⟨ψ,K,hK,hKmiss,?_⟩
  intro c
  by_cases hcβ : c = β
  · subst c
    have hsub : RowOrientation.occurs K β ⊆ (RowOrientation.occurs L β).erase q := by
      intro i hi
      have h := (mem_filter.mp hi).2
      by_cases hia : i ∈ A
      · simp [K,hia,hne] at h
      · have hiq : i ≠ q := fun he => hia (he.symm ▸ hqA)
        exact mem_erase.mpr ⟨hiq,mem_filter.mpr ⟨mem_univ _,by simpa [K,hia] using h⟩⟩
    have hh := card_le_card hsub
    rw [card_erase_of_mem (show q ∈ RowOrientation.occurs L β from mem_filter.mpr ⟨mem_univ _,hq⟩)] at hh
    omega
  · by_cases hcm : c = m
    · subst c
      apply le_trans (card_le_card _) hA
      intro i hi
      by_contra hn
      exact hmL i (by simpa [K,hn] using (mem_filter.mp hi).2)
    · apply le_trans (card_le_card _) (hfreq c hcβ)
      intro i hi
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      have h := (mem_filter.mp hi).2
      by_cases hia : i ∈ A
      · simpa [K,hia,hcm,hcβ] using h
      · simpa [K,hia] using h

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r62c_repair_physical_frequency
