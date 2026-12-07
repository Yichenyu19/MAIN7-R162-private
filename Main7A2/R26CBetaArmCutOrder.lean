import Main7A2.R26CCutVacancies

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
variable {x y u s t : V} {β : Fin k}

/-- Remove the three actual coloured edges on the arm, besides the root.
The only new operation is a complete swap on this actual cut graph. -/
abbrev armCut (G : SimpleGraph V) (x y u s t : V) : SimpleGraph V :=
  FanRoot (FanRoot (FanRoot (FanRoot G x y) y u) s t) u s

theorem armCut_le : armCut G x y u s t ≤ FanRoot G x y :=
  fun _ _ h => (fanRoot_adj_iff.mp (fanRoot_adj_iff.mp (fanRoot_adj_iff.mp h).1).1).1

theorem armCut_no_yu : ¬ (armCut G x y u s t).Adj y u := by
  intro h
  exact (fanRoot_adj_iff.mp (fanRoot_adj_iff.mp (fanRoot_adj_iff.mp h).1).1).2 rfl

theorem armCut_no_st : ¬ (armCut G x y u s t).Adj s t := by
  intro h
  exact (fanRoot_adj_iff.mp (fanRoot_adj_iff.mp h).1).2 rfl

theorem armCut_no_us : ¬ (armCut G x y u s t).Adj u s := by
  intro h
  exact (fanRoot_adj_iff.mp h).2 rfl

/-- If cutting the arm separates its middle vertex from the root-side
segment, an explicit legal four-edge refill contradicts uncolourability.
The remote edge gets beta (not alpha), so the two edges at s have
different colours. -/
theorem beta_arm_cut_order (T : AuditBetaPath.BetaTable G x y β)
    (hG : ¬ HasKColouring G k)
    (hys : y ≠ s) (hyt : y ≠ t) (hut : u ≠ t)
    (e : (FanRoot G x y).Adj y u)
    (f : (FanRoot G x y).Adj u s)
    (g : (FanRoot G x y).Adj s t)
    (hf : T.col.colour f = β)
    (ha : T.col.Missing t (T.col.colour e))
    (hb : T.col.Missing t β)
    (hγβ : T.col.colour g ≠ β)
    (hreach : ((T.col.restrict (armCut_le (G:=G) (x:=x) (y:=y) (u:=u) (s:=s) (t:=t))).twoColour
      (T.col.colour e) (T.col.colour g)).Reachable s y)
    (hsep : ¬ ((T.col.restrict (armCut_le (G:=G) (x:=x) (y:=y) (u:=u) (s:=s) (t:=t))).twoColour
      (T.col.colour e) (T.col.colour g)).Reachable s u) : False := by
  classical
  let α := T.col.colour e
  let γ := T.col.colour g
  have hαβ : α ≠ β := (T.missY β).2 rfl e
  have hαγ : α ≠ γ := fun h => ha g.symm ((T.col.symmetric g).symm.trans h.symm)
  let ρ := T.col.restrict (armCut_le (G:=G) (x:=x) (y:=y) (u:=u) (s:=s) (t:=t))
  have hyα : ρ.Missing y α :=
    missing_of_restrict_cut T.col armCut_le e armCut_no_yu
  have huα : ρ.Missing u α := by
    change ρ.Missing u (T.col.colour e)
    rw [T.col.symmetric e]
    exact missing_of_restrict_cut T.col armCut_le e.symm
      (fun h => armCut_no_yu h.symm)
  have hsγ : ρ.Missing s γ :=
    missing_of_restrict_cut T.col armCut_le g armCut_no_st
  have huβ : ρ.Missing u β := by
    rw [← hf]
    exact missing_of_restrict_cut T.col armCut_le f armCut_no_us
  have hsβ : ρ.Missing s β := by
    rw [← hf,T.col.symmetric f]
    exact missing_of_restrict_cut T.col armCut_le f.symm
      (fun h => armCut_no_us h.symm)
  have hxα : ρ.Missing x α := fun _ e => (T.missX α).2 hαβ (armCut_le e)
  have hxγ : ρ.Missing x γ := fun _ e => (T.missX γ).2 hγβ (armCut_le e)
  have hyβ : ρ.Missing y β := fun _ e => (T.missY β).2 rfl (armCut_le e)
  have htβ : ρ.Missing t β := fun _ e => hb (armCut_le e)
  let ψ := ρ.kempeSwap α γ s
  have hsα' : ψ.Missing s α :=
    (ρ.missing_kempeSwap α γ α s s SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hsγ)
  have huα' : ψ.Missing u α :=
    (ρ.missing_kempeSwap_of_not_reachable α γ α s u hsep).2 huα
  have hyγ' : ψ.Missing y γ :=
    (ρ.missing_kempeSwap α γ γ s y hreach).2
      (by rw [Equiv.swap_apply_right]; exact hyα)
  have hxγ' : ψ.Missing x γ := by
    by_cases hr : (ρ.twoColour α γ).Reachable s x
    · exact (ρ.missing_kempeSwap α γ γ s x hr).2
        (by rw [Equiv.swap_apply_right]; exact hxα)
    · exact (ρ.missing_kempeSwap_of_not_reachable α γ γ s x hr).2 hxγ
  have hβ (v : V) (hm : ρ.Missing v β) : ψ.Missing v β :=
    missing_swap_fixed_colour ρ α γ β s v hαβ.symm hγβ.symm hm
  let χ := ψ.restoreEdge α huα' hsα'
  have hχs : χ.Missing s β :=
    restoreEdge_missing_other ψ α β huα' hsα' (hβ s hsβ) hαβ
  have hχt : χ.Missing t β :=
    restoreEdge_missing_other ψ α β huα' hsα' (hβ t htβ) hαβ
  have hχu : χ.Missing u β :=
    restoreEdge_missing_other ψ α β huα' hsα' (hβ u huβ) hαβ
  have hχy : χ.Missing y β :=
    restoreEdge_missing_other ψ α β huα' hsα' (hβ y hyβ) hαβ
  have hχxγ : χ.Missing x γ :=
    restoreEdge_missing_other ψ α γ huα' hsα' hxγ' hαγ
  have hχyγ : χ.Missing y γ :=
    restoreEdge_missing_other ψ α γ huα' hsα' hyγ' hαγ
  let η := χ.restoreEdge β hχs hχt
  have hηy : η.Missing y β :=
    restoreEdge_missing_away χ β β hχs hχt hys hyt hχy
  have hηu : η.Missing u β :=
    restoreEdge_missing_away χ β β hχs hχt f.ne hut hχu
  let ζ := η.restoreEdge β hηy hηu
  have hζx : ζ.Missing x γ :=
    restoreEdge_missing_other η β γ hηy hηu
      (restoreEdge_missing_other χ β γ hχs hχt hχxγ hγβ.symm) hγβ.symm
  have hζy : ζ.Missing y γ :=
    restoreEdge_missing_other η β γ hηy hηu
      (restoreEdge_missing_other χ β γ hχs hχt hχyγ hγβ.symm) hγβ.symm
  exact hG ⟨ζ.restoreEdge γ hζx hζy⟩

end Main7A2
#print axioms Main7A2.beta_arm_cut_order
