import Main7A2.AuditR89CoveredPairSwap
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.TwoProjection
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {s x : V}
variable (φ : ProperEdgeColouring (FanRoot G s x) 7)

/-- Five covered positions suffice for the actual pair of
endpoints, at most two six-degree targets, and a protected
five-degree vertex, even if some targets coincide. -/
theorem spare_covered (hc : SevenCritical G) (e : G.Adj s x)
    (hs : G.degree s = 6) (hx : G.degree x = 5)
    (K : Finset V) (hK : K ⊆ Stems G s x) (hK6 : ∀ v ∈ K, G.degree v = 6)
    (hK2 : K.card ≤ 2)
    {t u y : V} (ht : t ∈ K) (hus : u ≠ s) (hux : u ≠ x)
    (hu : 5 ≤ G.degree u) (hys : y ≠ s) (hyx : y ≠ x) (hy : 5 ≤ G.degree y)
    {c : Fin 7} (hcc : c ∈ commonPresent φ)
    (htc : φ.Missing t c) (huc : φ.Missing u c) :
    ∃ m ∈ Covered φ, (∀ v ∈ K, ¬ φ.Missing v m) ∧
      ¬ φ.Missing u m ∧ ¬ φ.Missing y m := by
  classical
  have roots (v : V) (hv : v ∈ K) : v ≠ s ∧ v ≠ x := by
    obtain ⟨hvx,hvN⟩ := mem_erase.mp (hK hv)
    exact ⟨((G.mem_neighborFinset s v).1 hvN).ne.symm,hvx⟩
  have htm := covered_missing_strict φ e (roots t ht).1 (roots t ht).2 hcc htc
  have ht6 := hK6 t ht
  have ht0 : (CoveredMissing φ t).card = 0 := by omega
  have hu1 := covered_missing_strict φ e hus hux hcc huc
  have hy2 := covered_missing_le φ e hys hyx
  have hrest : (K.erase t).card ≤ 1 := by
    rw [card_erase_of_mem ht]
    omega
  have hrep : ∃ v ∈ K, ∀ w ∈ K, w = t ∨ w = v := by
    by_cases hh : (K.erase t).Nonempty
    · obtain ⟨v,hv⟩ := hh
      refine ⟨v,(mem_erase.mp hv).2,?_⟩
      intro w hw
      by_cases he : w = t
      · exact .inl he
      · exact .inr (card_le_one.mp hrest w (mem_erase.mpr ⟨he,hw⟩) v hv)
    · refine ⟨t,ht,?_⟩
      intro w hw
      by_cases he : w = t
      · exact .inl he
      · exact False.elim (hh ⟨w,mem_erase.mpr ⟨he,hw⟩⟩)
  obtain ⟨v,hv,hrep⟩ := hrep
  have hv1 := covered_missing_le φ e (roots v hv).1 (roots v hv).2
  have hv6 := hK6 v hv
  let B := CoveredMissing φ t ∪ CoveredMissing φ v ∪
    CoveredMissing φ u ∪ CoveredMissing φ y
  have hb1 := card_union_le (CoveredMissing φ t) (CoveredMissing φ v)
  have hb2 := card_union_le (CoveredMissing φ t ∪ CoveredMissing φ v) (CoveredMissing φ u)
  have hb3 := card_union_le (CoveredMissing φ t ∪ CoveredMissing φ v ∪ CoveredMissing φ u)
    (CoveredMissing φ y)
  have hB : B.card ≤ 4 := by dsimp [B]; omega
  obtain ⟨m,hm,hmB⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (Covered φ).card by rw [covered_card φ hc e hs hx]; omega)
  have hnot (w : V) (hsub : CoveredMissing φ w ⊆ B) : ¬ φ.Missing w m := by
    intro h
    exact hmB (hsub (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hm⟩))
  refine ⟨m,hm,?_,hnot u ?_,hnot y ?_⟩
  · intro w hw
    rcases hrep w hw with he | he
    · rw [he]
      exact hnot t (fun a ha => mem_union_left _ (mem_union_left _ (mem_union_left _ ha)))
    · rw [he]
      exact hnot v (fun a ha => mem_union_left _ (mem_union_left _ (mem_union_right _ ha)))
  · exact fun a ha => mem_union_left _ (mem_union_right _ ha)
  · exact fun a ha => mem_union_right _ ha

end Main7A2.AuditSpecial.TwoProjection
#print axioms Main7A2.AuditSpecial.TwoProjection.spare_covered
