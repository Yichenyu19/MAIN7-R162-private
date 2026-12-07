import Main7A2.R27CBetaTwoArmSeparation

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} [Fintype V] {P : SimpleGraph V} {k : ℕ}

/-- The third endpoint may miss the other colour. -/
theorem linked_missing_excludes_opposite (φ : ProperEdgeColouring P k)
    {a b : Fin k} {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : φ.Missing u a) (hv : φ.Missing v a) (hw : φ.Missing w b)
    (hl : (φ.twoColour a b).Reachable u v) :
    ¬ (φ.twoColour a b).Reachable u w := by
  intro hr
  have hbu : ¬ φ.Missing u b := fun hm =>
    huv.symm (NearOrbit.isolated_of_two_missing φ hu hm hl)
  have hbv : ¬ φ.Missing v b := fun hm =>
    huv (NearOrbit.isolated_of_two_missing φ hv hm hl.symm)
  have haw : ¬ φ.Missing w a := fun hm =>
    huw (NearOrbit.isolated_of_two_missing φ hm hw hr.symm)
  exact φ.three_kempe_ends_separate huv huw hvw
    (NearOrbit.endpoint_of_missing_present φ hu hbu)
    (NearOrbit.endpoint_of_missing_present φ hv hbv)
    (NearOrbit.endpoint_of_present_missing φ haw hw) hl hr

variable {G : SimpleGraph V} {x y u r z : V} {β α γ δ : Fin k}

/-- The final actual four-edge refill, after two disjoint-colour swaps.
Both separations in the alpha/gamma cut come from the first arm.
The only remaining orientation input is the beta/delta cut link to x. -/
theorem beta_kite_refill (T : AuditBetaPath.BetaTable G x y β)
    (hG : ¬ HasKColouring G k)
    (hux : u ≠ x) (hxy : x ≠ y) (hxr : x ≠ r)
    (e : (FanRoot G x y).Adj y u)
    (j : (FanRoot G x y).Adj u r) (l : (FanRoot G x y).Adj r z)
    (he : T.col.colour e = α) (hj : T.col.colour j = δ)
    (hl : T.col.colour l = γ)
    (hzβ : T.col.Missing z β) (hzδ : T.col.Missing z δ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαδ : α ≠ δ)
    (hγβ : γ ≠ β) (hγδ : γ ≠ δ) (hδβ : δ ≠ β)
    (hsepY : ¬ ((T.col.restrict (armCut_le (G:=G) (x:=x) (y:=y)
      (u:=u) (s:=r) (t:=z))).twoColour α γ).Reachable u y)
    (hsepR : ¬ ((T.col.restrict (armCut_le (G:=G) (x:=x) (y:=y)
      (u:=u) (s:=r) (t:=z))).twoColour α γ).Reachable u r)
    (hxlink : ((T.col.restrict (armCut_le (G:=G) (x:=x) (y:=y)
      (u:=u) (s:=r) (t:=z))).twoColour δ β).Reachable u x) : False := by
  classical
  let H := armCut G x y u r z
  let hHP : H ≤ FanRoot G x y := armCut_le
  let ρ := T.col.restrict hHP
  have huα : ρ.Missing u α := by
    rw [← he,T.col.symmetric e]
    exact missing_of_restrict_cut T.col hHP e.symm
      (fun h => armCut_no_yu h.symm)
  have hyα : ρ.Missing y α := by
    rw [← he]
    exact missing_of_restrict_cut T.col hHP e armCut_no_yu
  have hrγ : ρ.Missing r γ := by
    rw [← hl]
    exact missing_of_restrict_cut T.col hHP l armCut_no_st
  have huδ : ρ.Missing u δ := by
    rw [← hj]
    exact missing_of_restrict_cut T.col hHP j armCut_no_us
  have hrδ : ρ.Missing r δ := by
    rw [← hj,T.col.symmetric j]
    exact missing_of_restrict_cut T.col hHP j.symm (fun h => armCut_no_us h.symm)
  have hxδ : ρ.Missing x δ := fun _ h => (T.missX δ).2 hδβ (hHP h)
  have hxα : ρ.Missing x α := fun _ h => (T.missX α).2 hαβ (hHP h)
  have hxγ : ρ.Missing x γ := fun _ h => (T.missX γ).2 hγβ (hHP h)
  have hyβ : ρ.Missing y β := fun _ h => (T.missY β).2 rfl (hHP h)
  have hzβ' : ρ.Missing z β := fun _ h => hzβ (hHP h)
  have hzδ' : ρ.Missing z δ := fun _ h => hzδ (hHP h)
  have hyout := linked_missing_excludes_opposite ρ hux e.ne.symm hxy huδ hxδ hyβ hxlink
  have hrout := linked_missing_excludes_third ρ hux j.ne hxr huδ hxδ hrδ hxlink
  let ψ := ρ.kempeSwap α γ u
  have hK : ψ.twoColour δ β = ρ.twoColour δ β :=
    twoColour_disjoint_swap_restrict ρ le_rfl α γ δ β u
      hαδ.symm hγδ.symm hαβ.symm hγβ.symm
  have huγ' : ψ.Missing u γ :=
    (ρ.missing_kempeSwap α γ γ u u SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact huα)
  have hrγ' : ψ.Missing r γ :=
    (ρ.missing_kempeSwap_of_not_reachable α γ γ u r hsepR).2 hrγ
  have hyα' : ψ.Missing y α :=
    (ρ.missing_kempeSwap_of_not_reachable α γ α u y hsepY).2 hyα
  have hxα' : ψ.Missing x α := by
    by_cases h : (ρ.twoColour α γ).Reachable u x
    · exact (ρ.missing_kempeSwap α γ α u x h).2
        (by rw [Equiv.swap_apply_left]; exact hxγ)
    · exact (ρ.missing_kempeSwap_of_not_reachable α γ α u x h).2 hxα
  have hδ (v : V) (h : ρ.Missing v δ) : ψ.Missing v δ :=
    missing_swap_fixed_colour ρ α γ δ u v hαδ.symm hγδ.symm h
  have hβ (v : V) (h : ρ.Missing v β) : ψ.Missing v β :=
    missing_swap_fixed_colour ρ α γ β u v hαβ.symm hγβ.symm h
  let χ := ψ.kempeSwap δ β u
  have huβ : χ.Missing u β :=
    (ψ.missing_kempeSwap δ β β u u SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hδ u huδ)
  have hrδ' : χ.Missing r δ :=
    (ψ.missing_kempeSwap_of_not_reachable δ β δ u r (by rw [hK]; exact hrout)).2 (hδ r hrδ)
  have hyβ' : χ.Missing y β :=
    (ψ.missing_kempeSwap_of_not_reachable δ β β u y (by rw [hK]; exact hyout)).2 (hβ y hyβ)
  have hzδ'' : χ.Missing z δ := by
    by_cases hz : (ψ.twoColour δ β).Reachable u z
    · exact (ψ.missing_kempeSwap δ β δ u z hz).2
        (by rw [Equiv.swap_apply_left]; exact hβ z hzβ')
    · exact (ψ.missing_kempeSwap_of_not_reachable δ β δ u z hz).2 (hδ z hzδ')
  have hγ (v : V) (h : ψ.Missing v γ) : χ.Missing v γ :=
    missing_swap_fixed_colour ψ δ β γ u v hγδ hγβ h
  have hα (v : V) (h : ψ.Missing v α) : χ.Missing v α :=
    missing_swap_fixed_colour ψ δ β α u v hαδ hαβ h
  let η := χ.restoreEdge γ (hγ u huγ') (hγ r hrγ')
  have ηr : η.Missing r δ := restoreEdge_missing_other χ γ δ
    (hγ u huγ') (hγ r hrγ') hrδ' hγδ
  have ηz : η.Missing z δ := restoreEdge_missing_other χ γ δ
    (hγ u huγ') (hγ r hrγ') hzδ'' hγδ
  let ζ := η.restoreEdge δ ηr ηz
  have ζu : ζ.Missing u β := restoreEdge_missing_other η δ β ηr ηz
    (restoreEdge_missing_other χ γ β (hγ u huγ') (hγ r hrγ') huβ hγβ) hδβ
  have ζy : ζ.Missing y β := restoreEdge_missing_other η δ β ηr ηz
    (restoreEdge_missing_other χ γ β (hγ u huγ') (hγ r hrγ') hyβ' hγβ) hδβ
  let ξ := ζ.restoreEdge β ζy ζu
  have keep (v : V) (h : χ.Missing v α) : ξ.Missing v α :=
    restoreEdge_missing_other ζ β α ζy ζu
      (restoreEdge_missing_other η δ α ηr ηz
        (restoreEdge_missing_other χ γ α (hγ u huγ') (hγ r hrγ') h hαγ.symm)
        hαδ.symm) hαβ.symm
  exact hG ⟨ξ.restoreEdge α (keep x (hα x hxα')) (keep y (hα y hyα'))⟩

end Main7A2
#print axioms Main7A2.beta_kite_refill
