import Main7A2.AuditR88TwoProjectionLoss
open Main7 Finset Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.TwoProjection
open NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {s x : V}
variable (φ : ProperEdgeColouring (FanRoot G s x) 7)

def Covered : Finset (Fin 7) := univ \ commonPresent φ

def CoveredMissing (v : V) : Finset (Fin 7) :=
  φ.retainedMissing univ v ∩ Covered φ

theorem covered_card (hc : SevenCritical G) (e : G.Adj s x)
    (hs : G.degree s = 6) (hx : G.degree x = 5) : (Covered φ).card = 5 := by
  have h := commonPresent_card hc e φ
  unfold Covered
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

theorem covered_missing_le {v : V} (e : G.Adj s x)
    (hvs : v ≠ s) (hvx : v ≠ x) :
    (CoveredMissing φ v).card ≤ 7 - G.degree v := by
  have h := card_le_card (inter_subset_left :
    CoveredMissing φ v ⊆ φ.retainedMissing univ v)
  rw [remote_missing_card e hvs hvx φ] at h
  exact h

theorem covered_missing_strict {v : V} (e : G.Adj s x)
    (hvs : v ≠ s) (hvx : v ≠ x) {c : Fin 7}
    (hc : c ∈ commonPresent φ) (hm : φ.Missing v c) :
    (CoveredMissing φ v).card + 1 ≤ 7 - G.degree v := by
  have hnot : c ∉ CoveredMissing φ v := fun h =>
    (mem_sdiff.mp (mem_inter.mp h).2).2 hc
  have hsub : insert c (CoveredMissing φ v) ⊆ φ.retainedMissing univ v := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_filter.mpr ⟨mem_univ _,hm⟩
    · exact (mem_inter.mp ha).1
  have hh := card_le_card hsub
  rw [card_insert_of_notMem hnot,remote_missing_card e hvs hvx φ] at hh
  exact hh

/-- A common colour missing at two distinct exterior endpoints
can be introduced at at least one of them while preserving both
root palettes. Any vertex presenting the covered colour cannot
lose the common colour. -/
theorem separated_pair_swap (hc : SevenCritical G) (e : G.Adj s x)
    {t u : V} (hts : t ≠ s) (htx : t ≠ x) (hus : u ≠ s) (hux : u ≠ x)
    (htu : t ≠ u) {c m : Fin 7}
    (hcc : c ∈ commonPresent φ) (hm : m ∈ Covered φ)
    (htc : φ.Missing t c) (huc : φ.Missing u c)
    (htm : ¬ φ.Missing t m) (hum : ¬ φ.Missing u m) :
    ∃ ψ : ProperEdgeColouring (FanRoot G s x) 7,
      commonPresent ψ = commonPresent φ ∧
      (¬ ψ.Missing t c ∨ ¬ ψ.Missing u c) ∧
      (∀ v, ¬ φ.Missing v m → ¬ φ.Missing v c → ¬ ψ.Missing v c) ∧
      (∀ v a, a ≠ c → a ≠ m → (ψ.Missing v a ↔ φ.Missing v a)) := by
  classical
  have hcs := (mem_filter.mp hcc).2.1
  have hcx := (mem_filter.mp hcc).2.2
  have hcm : c ≠ m := fun h => (mem_sdiff.mp hm).2 (h ▸ hcc)
  have hmr : φ.Missing s m ∨ φ.Missing x m := by
    by_contra hn
    push Not at hn
    exact (mem_sdiff.mp hm).2 (mem_filter.mpr ⟨mem_univ _,hn.1,hn.2⟩)
  have finish (v : V) (hvc : φ.Missing v c) (hvm : ¬ φ.Missing v m)
      (hsafe : (φ.twoColour c m).Reachable v s → ¬ φ.Missing s m)
      (hxsafe : (φ.twoColour c m).Reachable v x → ¬ φ.Missing x m)
      (hvt : v = t ∨ v = u) :
      ∃ ψ : ProperEdgeColouring (FanRoot G s x) 7,
        commonPresent ψ = commonPresent φ ∧
        (¬ ψ.Missing t c ∨ ¬ ψ.Missing u c) ∧
        (∀ w, ¬ φ.Missing w m → ¬ φ.Missing w c → ¬ ψ.Missing w c) ∧
        (∀ w a, a ≠ c → a ≠ m → (ψ.Missing w a ↔ φ.Missing w a)) := by
    let ψ := φ.kempeSwap c m v
    have hfix (w : V) (a : Fin 7) (ha : a ≠ c) (hb : a ≠ m) :
        ψ.Missing w a ↔ φ.Missing w a := by
      by_cases h : (φ.twoColour c m).Reachable v w
      · simpa only [Equiv.swap_apply_of_ne_of_ne ha hb] using φ.missing_kempeSwap c m a v w h
      · exact φ.missing_kempeSwap_of_not_reachable c m a v w h
    have hp (w : V) (hwc : ¬ φ.Missing w c)
        (hw : (φ.twoColour c m).Reachable v w → ¬ φ.Missing w m) :
        ∀ a, ψ.Missing w a ↔ φ.Missing w a := by
      intro a
      by_cases hr : (φ.twoColour c m).Reachable v w
      · by_cases ha : a = c
        · subst a
          change (φ.kempeSwap c m v).Missing w c ↔ φ.Missing w c
          rw [φ.missing_kempeSwap c m c v w hr,Equiv.swap_apply_left]
          exact iff_of_false (hw hr) hwc
        · by_cases hb : a = m
          · subst a
            change (φ.kempeSwap c m v).Missing w m ↔ φ.Missing w m
            rw [φ.missing_kempeSwap c m m v w hr,Equiv.swap_apply_right]
            exact iff_of_false hwc (hw hr)
          · exact hfix w a ha hb
      · exact φ.missing_kempeSwap_of_not_reachable c m a v w hr
    have hpal : commonPresent ψ = commonPresent φ := by
      ext a
      simp only [commonPresent,mem_filter,mem_univ,true_and]
      rw [hp s hcs hsafe a,hp x hcx hxsafe a]
    have hv : ¬ ψ.Missing v c := by
      intro h
      have hh := (φ.missing_kempeSwap c m c v v SimpleGraph.Reachable.rfl).1 h
      rw [Equiv.swap_apply_left] at hh
      exact hvm hh
    refine ⟨ψ,hpal,hvt.elim (fun h => .inl (h ▸ hv)) (fun h => .inr (h ▸ hv)),?_,hfix⟩
    intro w hwm hwc h
    by_cases hr : (φ.twoColour c m).Reachable v w
    · have hh := (φ.missing_kempeSwap c m c v w hr).1 h
      rw [Equiv.swap_apply_left] at hh
      exact hwm hh
    · exact hwc ((φ.missing_kempeSwap_of_not_reachable c m c v w hr).1 h)
  rcases hmr with hms | hmx
  · have hmx' : ¬ φ.Missing x m := fun h => hc.no_seven_colour ⟨φ.restoreEdge m hms h⟩
    by_cases ht : (φ.twoColour c m).Reachable t s
    · have hu : ¬ (φ.twoColour c m).Reachable u s := by
        intro hu
        exact φ.three_kempe_ends_separate hts.symm hus.symm htu
          (endpoint_of_present_missing φ hcs hms)
          (endpoint_of_missing_present φ htc htm)
          (endpoint_of_missing_present φ huc hum) ht.symm hu.symm
      exact finish u huc hum (fun h => False.elim (hu h)) (fun _ => hmx') (.inr rfl)
    · exact finish t htc htm (fun h => False.elim (ht h)) (fun _ => hmx') (.inl rfl)
  · have hms' : ¬ φ.Missing s m := fun h => hc.no_seven_colour ⟨φ.restoreEdge m h hmx⟩
    by_cases ht : (φ.twoColour c m).Reachable t x
    · have hu : ¬ (φ.twoColour c m).Reachable u x := by
        intro hu
        exact φ.three_kempe_ends_separate htx.symm hux.symm htu
          (endpoint_of_present_missing φ hcx hmx)
          (endpoint_of_missing_present φ htc htm)
          (endpoint_of_missing_present φ huc hum) ht.symm hu.symm
      exact finish u huc hum (fun _ => hms') (fun h => False.elim (hu h)) (.inr rfl)
    · exact finish t htc htm (fun _ => hms') (fun h => False.elim (ht h)) (.inl rfl)

end Main7A2.AuditSpecial.TwoProjection
#print axioms Main7A2.AuditSpecial.TwoProjection.covered_card
#print axioms Main7A2.AuditSpecial.TwoProjection.covered_missing_le
#print axioms Main7A2.AuditSpecial.TwoProjection.covered_missing_strict
#print axioms Main7A2.AuditSpecial.TwoProjection.separated_pair_swap
