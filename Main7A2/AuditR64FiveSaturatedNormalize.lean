import Main7A2.AuditR64FiveSaturatedTransfer
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace FiveSaturation
variable {w y a b d : V} (R : FiveSaturation G w y a b d)
include R

/-- The target low leaf can always be made to miss the full root's
unique vacancy, without changing either root star. -/
theorem normalize_A (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G w y) 7)
    {β : Fin 7} (hβ : φ.Missing w β) :
    ∃ ψ : ProperEdgeColouring (FanRoot G w y) 7, FixedStars φ ψ ∧ ψ.Missing a β := by
  classical
  have hay := (fanRoot_spoke_iff.mp R.legA).2
  have hdy := (fanRoot_spoke_iff.mp R.legD).2
  have finish {ρ : ProperEdgeColouring (FanRoot G w y) 7} (hf : FixedStars φ ρ)
      {m : Fin 7} (hmy : ρ.Missing y m) (hma : ρ.Missing a m) :
      ∃ ψ : ProperEdgeColouring (FanRoot G w y) 7, FixedStars φ ψ ∧ ψ.Missing a β := by
    let ψ := ρ.kempeSwap β m a
    have hfix := R.beta_swap_fixed hc ρ R.legA.ne.symm hay (hf.missingW.2 hβ) hmy (.inr hma)
    exact ⟨ψ,hf.trans hfix,(ρ.missing_kempeSwap β m β a a SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hma)⟩
  by_cases haβ : φ.Missing a β
  · exact ⟨φ,FixedStars.refl φ,haβ⟩
  by_cases hA : ∃ m, φ.Missing y m ∧ φ.Missing a m
  · obtain ⟨m,hmy,hma⟩ := hA
    exact finish (FixedStars.refl φ) hmy hma
  have haM : ∀ m, φ.Missing y m → ¬ φ.Missing a m := fun m hm ha => hA ⟨m,hm,ha⟩
  obtain ⟨hab,had⟩ := R.other_two_missing hc φ hβ haβ haM
  by_cases hB : ∃ m, φ.Missing y m ∧ φ.Missing b m
  · obtain ⟨m,hmy,hmb⟩ := hB
    obtain ⟨ρ,hf,hma⟩ := R.transfer_missing_to_A hc φ hmy hmb hab
    exact finish hf (hf.missingY.2 hmy) hma
  by_cases hbβ : φ.Missing b β
  · obtain ⟨ρ,hf,m,hmy,hma⟩ := R.transfer_beta_to_A hc φ hβ hbβ hab
    exact finish hf hmy hma
  by_cases hD : ∃ m, φ.Missing y m ∧ φ.Missing d m
  · obtain ⟨m,hmy,hmd⟩ := hD
    obtain ⟨ρ,hf,hma⟩ := R.flip.transfer_missing_to_A hc φ hmy hmd had
    exact finish hf (hf.missingY.2 hmy) hma
  by_cases hdβ : φ.Missing d β
  · obtain ⟨ρ,hf,m,hmy,hma⟩ := R.flip.transfer_beta_to_A hc φ hβ hdβ had
    exact finish hf hmy hma
  have hdM : ∀ m, φ.Missing y m → ¬ φ.Missing d m := fun m hm hd => hD ⟨m,hm,hd⟩
  have hdc := (R.rotate.rotate.other_two_missing hc φ hβ hdβ hdM).2
  obtain ⟨m,hmy⟩ := R.exists_y_missing φ
  let c := φ.colour R.legB
  have hcR : c ∈ commonPresent φ := R.rotate.legA_common hc φ
  have hyw := R.common_root_link hc φ hmy hcR
  have hmne : φ.colour R.legD ≠ m := fun h => (mem_filter.mp (R.rotate.rotate.legA_common hc φ)).2.2 (h.symm ▸ hmy)
  have hdne : φ.colour R.legD ≠ c := φ.proper R.legD R.legB R.bd.symm
  by_cases hreach : (φ.twoColour m c).Reachable a y
  · have hsepD : ¬ (φ.twoColour m c).Reachable d y := by
      intro h
      exact φ.three_kempe_ends_separate hay.symm hdy.symm R.ad
        (NearOrbit.endpoint_of_missing_present φ hmy (mem_filter.mp hcR).2.2)
        (NearOrbit.endpoint_of_present_missing φ (haM m hmy) hab)
        (NearOrbit.endpoint_of_present_missing φ (hdM m hmy) hdc)
        hreach.symm h.symm
    have hsepW : ¬ (φ.twoColour m c).Reachable d w := fun h => hsepD (h.trans hyw.symm)
    let ρ := φ.kempeSwap m c d
    have hfix : FixedStars φ ρ := fixedStars_of_separated φ hsepW hsepD
    have hmd : ρ.Missing d m :=
      (φ.missing_kempeSwap m c m d d SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_left]; exact hdc)
    have hρad : ρ.Missing a (ρ.colour R.legD) := by
      rw [hfix.atW R.legD]
      exact missing_swap_fixed_colour φ m c _ d a hmne hdne had
    obtain ⟨ψ,hf,hma⟩ := R.flip.transfer_missing_to_A hc ρ (hfix.missingY.2 hmy) hmd hρad
    exact finish (hfix.trans hf) (hf.missingY.2 (hfix.missingY.2 hmy)) hma
  · have hsepW : ¬ (φ.twoColour m c).Reachable a w := fun h => hreach (h.trans hyw.symm)
    let ρ := φ.kempeSwap m c a
    have hf : FixedStars φ ρ := fixedStars_of_separated φ hsepW hreach
    have hma : ρ.Missing a m :=
      (φ.missing_kempeSwap m c m a a SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_left]; exact hab)
    exact finish hf (hf.missingY.2 hmy) hma

theorem prepare_A_stem (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G w y) 7)
    {x : V} (f : (FanRoot G w y).Adj y x)
    {β : Fin 7} (hβ : φ.Missing w β) (hcol : φ.colour f = φ.colour R.legA) :
    ∃ ψ : ProperEdgeColouring (FanRoot G w y) 7, ψ.Missing w (ψ.colour f) := by
  classical
  obtain ⟨ρ,hfix,hmiss⟩ := R.normalize_A hc φ hβ
  obtain ⟨ψ,_,hkeep,_,hwc,_⟩ := recolour_edge_exact ρ R.legA (hfix.missingW.2 hβ) hmiss
  have hne : s(y,x) ≠ s(w,a) := quartic_pair_ne R.edge.ne.symm (fanRoot_spoke_iff.mp R.legA).2.symm
  have he : ψ.colour f = ρ.colour R.legA :=
    (hkeep f hne).trans ((hfix.atY f).trans (hcol.trans (hfix.atW R.legA).symm))
  exact ⟨ψ,he.symm ▸ hwc⟩

/-- The root can be moved from the saturated support to any other
neighbour, with its newly filled stem outside the common palette. -/
theorem prepare_any_stem (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G w y) 7)
    {x : V} (f : (FanRoot G w y).Adj y x) :
    ∃ ψ : ProperEdgeColouring (FanRoot G w y) 7, ψ.Missing w (ψ.colour f) := by
  classical
  obtain ⟨β,hβ⟩ := R.root_missing φ
  have hwb : φ.Missing w β := by
    have h : β ∈ φ.retainedMissing univ w := by rw [hβ]; simp
    exact (mem_filter.mp h).2
  rcases R.colour_cases hc φ hwb (φ.colour f) with h | h | h
  · exact ⟨φ,h.symm ▸ hwb⟩
  · rw [R.common_triple hc φ] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with h | h | h
    · exact R.prepare_A_stem hc φ f hwb h
    · exact R.rotate.prepare_A_stem hc φ f hwb h
    · exact R.rotate.rotate.prepare_A_stem hc φ f hwb h
  · exact False.elim (h f rfl)

end FiveSaturation
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.FiveSaturation.normalize_A
#print axioms Main7A2.AuditSpecial.FiveSaturation.prepare_A_stem
#print axioms Main7A2.AuditSpecial.FiveSaturation.prepare_any_stem
