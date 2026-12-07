import Main7A2.R27CBetaArmSide

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
variable {x y u s t r z : V} {β δ : Fin k}

/-- A common two-arm colour table forces the donor onto the beta/delta
root component. Swapping off that component would put BOTH distinct
terminal endpoints on the same side of the cut first stem. -/
theorem beta_two_arm_root_link (T : AuditBetaPath.BetaTable G x y β)
    (hG : ¬ HasKColouring G k)
    (hxy : x ≠ y) (hxu : x ≠ u) (hxs : x ≠ s) (hxt : x ≠ t)
    (hxr : x ≠ r) (hxz : x ≠ z)
    (hys : y ≠ s) (hyt : y ≠ t) (hut : u ≠ t)
    (hyr : y ≠ r) (hyz : y ≠ z) (huz : u ≠ z) (htz : t ≠ z)
    (e : (FanRoot G x y).Adj y u)
    (f : (FanRoot G x y).Adj u s) (g : (FanRoot G x y).Adj s t)
    (j : (FanRoot G x y).Adj u r) (l : (FanRoot G x y).Adj r z)
    (hf : T.col.colour f = β) (hj : T.col.colour j = δ)
    (hg : T.col.colour l = T.col.colour g)
    (hta : T.col.Missing t (T.col.colour e)) (htb : T.col.Missing t β)
    (hza : T.col.Missing z (T.col.colour e)) (hzb : T.col.Missing z β)
    (hzd : T.col.Missing z δ)
    (hγβ : T.col.colour g ≠ β) (hγδ : T.col.colour g ≠ δ)
    (hαδ : T.col.colour e ≠ δ) (hδβ : δ ≠ β) :
    (T.col.twoColour β δ).Reachable u y := by
  classical
  let α := T.col.colour e
  let γ := T.col.colour g
  let P := FanRoot G x y
  let H := stemCut G x y u
  let hHP : H ≤ P := stemCut_le
  let ρ := T.col.restrict hHP
  have hαβ : α ≠ β := (T.missY β).2 rfl e
  have ht := beta_arm_terminal_side T hG hxy hxu hxs hxt hys hyt hut
    e f g hf hta htb hγβ
  by_contra hn
  have hx : ¬ (T.col.twoColour β δ).Reachable u x := by
    intro hr
    apply hn
    have hroot := T.col.reachable_missing_of_uncolourable hG δ β
      ((T.missX δ).2 hδβ) ((T.missY β).2 rfl)
    have hEq : T.col.twoColour δ β = T.col.twoColour β δ := by
      ext v w
      exact exists_congr (fun _ => or_comm)
    rw [hEq] at hroot
    exact hr.trans hroot
  let ψ := T.col.kempeSwap β δ u
  let U : AuditBetaPath.BetaTable G x y β :=
    ⟨ψ,fun c => (T.col.missing_kempeSwap_of_not_reachable β δ c u x hx).trans (T.missX c),
      fun c => (T.col.missing_kempeSwap_of_not_reachable β δ c u y hn).trans (T.missY c)⟩
  have he : U.col.colour e = α := T.col.kempeSwap_colour_of_not_reachable β δ e hn
  have hj' : U.col.colour j = β := by
    change ψ.colour j = β
    rw [T.col.kempeSwap_colour_of_reachable β δ j SimpleGraph.Reachable.rfl,
      hj,Equiv.swap_apply_right]
  have hl : U.col.colour l = γ := by
    change ψ.colour l = γ
    by_cases hr : (T.col.twoColour β δ).Reachable u r
    · rw [T.col.kempeSwap_colour_of_reachable β δ l hr,hg,
        Equiv.swap_apply_of_ne_of_ne hγβ hγδ]
    · rw [T.col.kempeSwap_colour_of_not_reachable β δ l hr,hg]
  have hza' : U.col.Missing z (U.col.colour e) := by
    rw [he]
    exact missing_swap_fixed_colour T.col β δ α u z hαβ hαδ hza
  have hzb' : U.col.Missing z β := by
    change ψ.Missing z β
    by_cases hr : (T.col.twoColour β δ).Reachable u z
    · exact (T.col.missing_kempeSwap β δ β u z hr).2
        (by rw [Equiv.swap_apply_left]; exact hzd)
    · exact (T.col.missing_kempeSwap_of_not_reachable β δ β u z hr).2 hzb
  have hlβ : U.col.colour l ≠ β := by rw [hl]; exact hγβ
  have hz := beta_arm_terminal_side U hG hxy hxu hxr hxz hyr hyz huz
    e j l hj' hza' hzb' hlβ
  rw [he,hl] at hz
  have hsame := twoColour_disjoint_swap_restrict T.col hHP β δ α γ u
    hαβ hαδ hγβ hγδ
  change ((ψ.restrict hHP).twoColour α γ).Reachable u z at hz
  rw [hsame] at hz
  have huα : ρ.Missing u α := by
    change ρ.Missing u (T.col.colour e)
    rw [T.col.symmetric e]
    exact missing_of_restrict_cut T.col hHP e.symm (fun h =>
      (fanRoot_adj_iff.mp h).2 (Sym2.eq_swap (a:=u) (b:=y)))
  have htα : ρ.Missing t α := fun _ h => hta (hHP h)
  have hzα : ρ.Missing z α := fun _ h => hza (hHP h)
  have huγ : ¬ ρ.Missing u γ := fun hm =>
    hut.symm (NearOrbit.isolated_of_two_missing ρ huα hm ht)
  have htγ : ¬ ρ.Missing t γ := fun hm =>
    hut (NearOrbit.isolated_of_two_missing ρ htα hm ht.symm)
  have hzγ : ¬ ρ.Missing z γ := fun hm =>
    huz (NearOrbit.isolated_of_two_missing ρ hzα hm hz.symm)
  exact ρ.three_kempe_ends_separate hut huz htz
    (NearOrbit.endpoint_of_missing_present ρ huα huγ)
    (NearOrbit.endpoint_of_missing_present ρ htα htγ)
    (NearOrbit.endpoint_of_missing_present ρ hzα hzγ) ht hz

end Main7A2
#print axioms Main7A2.beta_two_arm_root_link
