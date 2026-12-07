import Main7A2.CollabPrivateNStem
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x s z t : V}

/-- Two-leaf multifan lock in the original physical root table.
Only criticality and the colours on the fan are required. -/
theorem collab_private_fan_lock (hc : SevenCritical G) (e : G.Adj x s)
    (hts : t ≠ s) (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t) (ha : φ.Missing s (φ.colour l))
    {m r : Fin 7} (hm : φ.Missing x m) (hr : r ∈ commonPresent φ)
    (hrt : φ.Missing t r) : (φ.twoColour r m).Reachable t x := by
  classical
  by_contra hsep
  let ψ := φ.kempeSwap r m t
  have hma : φ.colour l ≠ m := fun he => hm l he
  have hra : φ.colour l ≠ r := fun he => (mem_filter.mp hr).2.2 (he ▸ ha)
  have hl : ψ.colour l = φ.colour l :=
    φ.kempeSwap_colour_of_not_reachable r m l hsep
  have ha' : ψ.Missing s (ψ.colour l) := by
    rw [hl]
    exact (AuditReceiver.kempe_missing_fixed_iff φ r m (φ.colour l) t s hra hma).2 ha
  have hx' := (φ.missing_kempeSwap_of_not_reachable r m m t x hsep).2 hm
  have ht' : ψ.Missing t m :=
    (φ.missing_kempeSwap r m m t t SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hrt)
  obtain ⟨χ,hmove,_⟩ := ψ.exists_fanMove e l ha'
  exact hc.no_seven_colour ⟨χ.restoreEdge m ((hmove.missing_centre m).2 hx')
    (hmove.missing_away l.ne.symm hts ht')⟩

/-- A common-colour exchange from an exterior endpoint preserves
both root missing sets, the first root star, and the private fan. -/
theorem collab_private_fan_exterior_swap (hc : SevenCritical G) (e : G.Adj x s)
    (hts : t ≠ s) (htz : t ≠ z) (hzx : z ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t) (ha : φ.Missing s (φ.colour l))
    {m r : Fin 7} (hm : φ.Missing x m) (hr : r ∈ commonPresent φ)
    (hrt : φ.Missing t r) (hrz : φ.Missing z r ∧ ¬ φ.Missing z m ∨
      ¬ φ.Missing z r ∧ φ.Missing z m) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x s) 7,
      (∀ c, ψ.Missing x c ↔ φ.Missing x c) ∧
      (∀ c, ψ.Missing s c ↔ φ.Missing s c) ∧
      (∀ v (h : (FanRoot G x s).Adj x v), ψ.colour h = φ.colour h) ∧
      ψ.Missing t r ∧
      (∀ v (h : (FanRoot G x s).Adj z v), ψ.colour h = Equiv.swap r m (φ.colour h)) ∧
      (∀ c, ψ.Missing z c ↔ φ.Missing z (Equiv.swap r m c)) := by
  classical
  have hlink := collab_private_fan_lock hc e hts φ l ha hm hr hrt
  have hxr := (mem_filter.mp hr).2.1
  have hsr := (mem_filter.mp hr).2.2
  have hsm : ¬ φ.Missing s m := fun h => hc.no_seven_colour ⟨φ.restoreEdge m hm h⟩
  have htm : ¬ φ.Missing t m := by
    intro h
    exact l.ne (NearOrbit.isolated_of_two_missing φ hrt h hlink)
  have epX := NearOrbit.endpoint_of_present_missing φ hxr hm
  have epT := NearOrbit.endpoint_of_missing_present φ hrt htm
  have epZ : ∃! v, (φ.twoColour r m).Adj z v := by
    rcases hrz with h | h
    · exact NearOrbit.endpoint_of_missing_present φ h.1 h.2
    · exact NearOrbit.endpoint_of_present_missing φ h.1 h.2
  have hsep : ¬ (φ.twoColour r m).Reachable z x := fun h =>
    φ.three_kempe_ends_separate l.ne hzx.symm htz epX epT epZ hlink.symm h.symm
  have hsepT : ¬ (φ.twoColour r m).Reachable z t := fun h => hsep (h.trans hlink)
  let ψ := φ.kempeSwap r m z
  refine ⟨ψ,fun c => φ.missing_kempeSwap_of_not_reachable r m c z x hsep,
    ?_,fun v h => φ.kempeSwap_colour_of_not_reachable r m h hsep,
    (φ.missing_kempeSwap_of_not_reachable r m r z t hsepT).2 hrt,
    fun v h => φ.kempeSwap_colour_of_reachable r m h SimpleGraph.Reachable.rfl,
    fun c => φ.missing_kempeSwap r m c z z SimpleGraph.Reachable.rfl⟩
  intro c
  by_cases h : (φ.twoColour r m).Reachable z s
  · rw [show ψ.Missing s c ↔ φ.Missing s (Equiv.swap r m c) from φ.missing_kempeSwap r m c z s h]
    by_cases hcr : c = r
    · subst c; rw [Equiv.swap_apply_left]; exact iff_of_false hsm hsr
    by_cases hcm : c = m
    · subst c; rw [Equiv.swap_apply_right]; exact iff_of_false hsr hsm
    rw [Equiv.swap_apply_of_ne_of_ne hcr hcm]
  · exact φ.missing_kempeSwap_of_not_reachable r m c z s h

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.collab_private_fan_lock
#print axioms Main7A2.AuditSpecial.ProtectedRouting.collab_private_fan_exterior_swap
