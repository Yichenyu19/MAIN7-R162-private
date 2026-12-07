import Main7A2.R29CForkBridge

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} {G P : SimpleGraph V} {k : ℕ}

theorem swap_colour_fixed (φ : ProperEdgeColouring P k)
    (a b : Fin k) (r : V) {v w : V} (e : P.Adj v w)
    (ha : φ.colour e ≠ a) (hb : φ.colour e ≠ b) :
    (φ.kempeSwap a b r).colour e = φ.colour e := by
  by_cases hr : (φ.twoColour a b).Reachable r v
  · rw [φ.kempeSwap_colour_of_reachable a b e hr,Equiv.swap_apply_of_ne_of_ne ha hb]
  · exact φ.kempeSwap_colour_of_not_reachable a b e hr

/-- The third endpoint can miss the same colour as the first endpoint,
while the two connected endpoints miss opposite colours. -/
theorem linked_opposite_excludes_same [Fintype V] (φ : ProperEdgeColouring P k)
    {a b : Fin k} {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : φ.Missing u a) (hv : φ.Missing v b) (hw : φ.Missing w a)
    (hl : (φ.twoColour a b).Reachable u v) :
    ¬ (φ.twoColour a b).Reachable u w := by
  intro hr
  have hbu : ¬ φ.Missing u b := fun hm =>
    huv.symm (NearOrbit.isolated_of_two_missing φ hu hm hl)
  have hav : ¬ φ.Missing v a := fun hm =>
    huv (NearOrbit.isolated_of_two_missing φ hm hv hl.symm)
  have hbw : ¬ φ.Missing w b := fun hm =>
    huw (NearOrbit.isolated_of_two_missing φ hw hm hr.symm)
  exact φ.three_kempe_ends_separate huv huw hvw
    (NearOrbit.endpoint_of_missing_present φ hu hbu)
    (NearOrbit.endpoint_of_present_missing φ hav hv)
    (NearOrbit.endpoint_of_missing_present φ hw hbw) hl hr

variable {x y u s : V} {c d : Fin k}

/-- The final four-vertex patch can be filled using only two colours:
cut xy=c and yu=d, then fill xy=d, yu=c, us=d. The d edges
are physically disjoint. -/
theorem fork_tail_first_refill (φ : ProperEdgeColouring (FanRoot G u s) k)
    (hG : ¬ HasKColouring G k)
    (e : (FanRoot G u s).Adj x y) (f : (FanRoot G u s).Adj y u)
    (he : φ.colour e = c) (hf : φ.colour f = d)
    (hxd : φ.Missing x d) (huc : φ.Missing u c) (hsd : φ.Missing s d)
    (hxu : x ≠ u) (hxs : x ≠ s) (hys : y ≠ s) (hcd : c ≠ d) : False := by
  let P := FanRoot G u s
  let Q := FanRoot P y u
  let H := FanRoot Q x y
  have hQP : Q ≤ P := fun _ _ h => (fanRoot_adj_iff.mp h).1
  have hHQ : H ≤ Q := fun _ _ h => (fanRoot_adj_iff.mp h).1
  let ρ := φ.restrict hQP
  let σ := ρ.restrict hHQ
  have e' : Q.Adj x y := fanRoot_adj_of_ne e e.ne hxu
  have hyD : ρ.Missing y d := by
    rw [← hf]
    exact missing_of_restrict_cut φ hQP f (fun h => (fanRoot_adj_iff.mp h).2 rfl)
  have huD : ρ.Missing u d := by
    rw [← hf,φ.symmetric f]
    exact missing_of_restrict_cut φ hQP f.symm
      (fun h => (fanRoot_adj_iff.mp h.symm).2 rfl)
  have hyC : σ.Missing y c := by
    have hh : ρ.colour e'.symm = c := (φ.symmetric e).symm.trans he
    rw [← hh]
    exact missing_of_restrict_cut ρ hHQ e'.symm
      (fun h => (fanRoot_adj_iff.mp h.symm).2 rfl)
  have hxD : σ.Missing x d := fun _ h => hxd (hQP (hHQ h))
  have hyD' : σ.Missing y d := fun _ h => hyD (hHQ h)
  let η := σ.restoreEdge d hxD hyD'
  have huC : η.Missing u c :=
    restoreEdge_missing_other σ d c hxD hyD'
      (fun _ h => huc (hQP (hHQ h))) hcd.symm
  have hyC' : η.Missing y c :=
    restoreEdge_missing_other σ d c hxD hyD' hyC hcd.symm
  have huD' : η.Missing u d :=
    restoreEdge_missing_away σ d d hxD hyD' hxu.symm f.ne.symm
      (fun _ h => huD (hHQ h))
  have hsD' : η.Missing s d :=
    restoreEdge_missing_away σ d d hxD hyD' hxs.symm hys.symm
      (fun _ h => hsd (hQP (hHQ h)))
  let ζ := η.restoreEdge c hyC' huC
  have huD'' : ζ.Missing u d :=
    restoreEdge_missing_other η c d hyC' huC huD' hcd
  have hsD'' : ζ.Missing s d :=
    restoreEdge_missing_other η c d hyC' huC hsD' hcd
  exact hG ⟨ζ.restoreEdge d huD'' hsD''⟩

end Main7A2
#print axioms Main7A2.linked_opposite_excludes_same
#print axioms Main7A2.fork_tail_first_refill
