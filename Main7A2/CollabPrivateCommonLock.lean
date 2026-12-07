import Main7A2.AuditR113PrivateTerminalC
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x s z t q : V}
variable (w : Fin 2 → V)
variable (f : ∀ i, (FanRoot G x s).Adj x (w i))
variable (g : ∀ i, (FanRoot G x s).Adj z (w i))

include f g in
/-- A private common-colour vacancy forces a physical Kempe lock,
provided a different covered vacancy at the exterior owner can
be reserved. This uses R113's C-terminal theorem, not an assumed
terminal restoration in the common palette. -/
theorem collab_private_common_lock (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (htx : t ≠ x) (htz : t ≠ z) (hts : t ≠ s)
    (hpriv : ¬ G.Adj z t) (hw : Function.Injective w)
    (htw : ∀ i, t ≠ w i) (hqw : ∀ i, q ≠ w i) (htq : t ≠ q)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t) (j : (FanRoot G x s).Adj x q)
    {r m δ : Fin 7} (hr : r ∈ commonPresent φ) (hrt : φ.Missing t r)
    (hm : φ.Missing x m) (hδ : φ.Missing z δ)
    (hδC : φ.Missing x δ ∨ φ.Missing s δ) (hδm : δ ≠ m) :
    ¬ φ.Missing t m ∧ (φ.twoColour r m).Reachable t x := by
  classical
  have hδr : δ ≠ r := by
    intro he
    obtain ⟨_,hx,hs⟩ := mem_filter.mp hr
    exact hδC.elim (fun h => hx (he ▸ h)) (fun h => hs (he ▸ h))
  have htm : ¬ φ.Missing t m := fun hh =>
    private_terminal_c w f g hc e dx ds hzx hzs hn htx htz hts hpriv hw htw hqw htq
      φ l j hh (.inl hm) hδ hδC hδm
  refine ⟨htm,?_⟩
  by_contra hsep
  let ψ := φ.kempeSwap r m t
  have hm' : ψ.Missing x m :=
    (φ.missing_kempeSwap_of_not_reachable r m m t x hsep).2 hm
  have hmt : ψ.Missing t m :=
    (φ.missing_kempeSwap r m m t t SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hrt)
  have fixed (v : V) : ψ.Missing v δ ↔ φ.Missing v δ :=
    AuditReceiver.kempe_missing_fixed_iff φ r m δ t v hδr hδm
  exact private_terminal_c w f g hc e dx ds hzx hzs hn htx htz hts hpriv hw htw hqw htq
    ψ l j hmt (.inl hm') ((fixed z).2 hδ)
    (hδC.elim (fun h => .inl ((fixed x).2 h)) (fun h => .inr ((fixed s).2 h))) hδm

include f g in
/-- If the private common-colour vacancy is also vacant at the
exterior owner, its separated component creates a second covered
vacancy. Therefore this situation is excluded as soon as the
two-covered-vacancy case is excluded globally. -/
theorem collab_unused_common_to_double (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (htx : t ≠ x) (htz : t ≠ z) (hts : t ≠ s)
    (hpriv : ¬ G.Adj z t) (hw : Function.Injective w)
    (htw : ∀ i, t ≠ w i) (hqw : ∀ i, q ≠ w i) (htq : t ≠ q)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t) (j : (FanRoot G x s).Adj x q)
    {r m δ : Fin 7} (hr : r ∈ commonPresent φ) (hrt : φ.Missing t r)
    (hrz : φ.Missing z r) (hm : φ.Missing x m) (hδ : φ.Missing z δ)
    (hδC : φ.Missing x δ ∨ φ.Missing s δ) (hδm : δ ≠ m) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x s) 7,
      ψ.Missing z m ∧ ψ.Missing x m ∧ ψ.Missing z δ ∧
      (ψ.Missing x δ ∨ ψ.Missing s δ) := by
  classical
  by_cases hmz : φ.Missing z m
  · exact ⟨φ,hmz,hm,hδ,hδC⟩
  obtain ⟨htm,hlink⟩ := collab_private_common_lock w f g hc e dx ds hzx hzs hn
    htx htz hts hpriv hw htw hqw htq φ l j hr hrt hm hδ hδC hδm
  have hxr : ¬ φ.Missing x r := (mem_filter.mp hr).2.1
  have hδr : δ ≠ r := by
    intro he
    obtain ⟨_,hx,hs⟩ := mem_filter.mp hr
    exact hδC.elim (fun h => hx (he ▸ h)) (fun h => hs (he ▸ h))
  have hsep : ¬ (φ.twoColour r m).Reachable z x := by
    intro h
    exact φ.three_kempe_ends_separate htx.symm hzx.symm htz
      (NearOrbit.endpoint_of_present_missing φ hxr hm)
      (NearOrbit.endpoint_of_missing_present φ hrt htm)
      (NearOrbit.endpoint_of_missing_present φ hrz hmz) hlink.symm h.symm
  let ψ := φ.kempeSwap r m z
  have fixed (v : V) : ψ.Missing v δ ↔ φ.Missing v δ :=
    AuditReceiver.kempe_missing_fixed_iff φ r m δ z v hδr hδm
  exact ⟨ψ,(φ.missing_kempeSwap r m m z z SimpleGraph.Reachable.rfl).2
    (by rw [Equiv.swap_apply_right]; exact hrz),
    (φ.missing_kempeSwap_of_not_reachable r m m z x hsep).2 hm,
    (fixed z).2 hδ,hδC.elim (fun h => .inl ((fixed x).2 h)) (fun h => .inr ((fixed s).2 h))⟩

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.collab_private_common_lock
#print axioms Main7A2.AuditSpecial.ProtectedRouting.collab_unused_common_to_double
