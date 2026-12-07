import Main7A2.AuditR64FiveSaturatedPalette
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

/-- No root-star colour changes in the vacancy preparation. -/
structure FixedStars (φ ψ : ProperEdgeColouring (FanRoot G w y) 7) : Prop where
  atW : ∀ {v : V} (f : (FanRoot G w y).Adj w v), ψ.colour f = φ.colour f
  atY : ∀ {v : V} (f : (FanRoot G w y).Adj y v), ψ.colour f = φ.colour f

omit R in
theorem FixedStars.refl (φ : ProperEdgeColouring (FanRoot G w y) 7) :
    FixedStars φ φ := ⟨fun _ => rfl,fun _ => rfl⟩

omit R in
theorem FixedStars.trans {φ ψ χ : ProperEdgeColouring (FanRoot G w y) 7}
    (h : FixedStars φ ψ) (h' : FixedStars ψ χ) : FixedStars φ χ :=
  ⟨fun f => (h'.atW f).trans (h.atW f),fun f => (h'.atY f).trans (h.atY f)⟩

omit R in
theorem FixedStars.missingW {φ ψ : ProperEdgeColouring (FanRoot G w y) 7}
    (h : FixedStars φ ψ) {c : Fin 7} : ψ.Missing w c ↔ φ.Missing w c := by
  constructor
  · intro hm v f hf; exact hm f ((h.atW f).trans hf)
  · intro hm v f hf; exact hm f ((h.atW f).symm.trans hf)

omit R in
theorem FixedStars.missingY {φ ψ : ProperEdgeColouring (FanRoot G w y) 7}
    (h : FixedStars φ ψ) {c : Fin 7} : ψ.Missing y c ↔ φ.Missing y c := by
  constructor
  · intro hm v f hf; exact hm f ((h.atY f).trans hf)
  · intro hm v f hf; exact hm f ((h.atY f).symm.trans hf)

omit R in
theorem fixedStars_of_separated (φ : ProperEdgeColouring (FanRoot G w y) 7)
    {m c : Fin 7} {z : V}
    (hw : ¬ (φ.twoColour m c).Reachable z w)
    (hy : ¬ (φ.twoColour m c).Reachable z y) :
    FixedStars φ (φ.kempeSwap m c z) :=
  ⟨fun f => φ.kempeSwap_colour_of_not_reachable m c f hw,
   fun f => φ.kempeSwap_colour_of_not_reachable m c f hy⟩

theorem beta_swap_fixed (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G w y) 7)
    {z : V} (hzw : z ≠ w) (hzy : z ≠ y)
    {β m : Fin 7} (hβ : φ.Missing w β) (hm : φ.Missing y m)
    (hz : φ.Missing z β ∨ φ.Missing z m) :
    FixedStars φ (φ.kempeSwap β m z) := by
  obtain ⟨hw,hy⟩ := five_six_exterior_outside_swap hc R.edge φ hzw hzy hβ hm hz
  exact fixedStars_of_separated φ hw hy

theorem exists_y_missing (φ : ProperEdgeColouring (FanRoot G w y) 7) :
    ∃ m, φ.Missing y m := by
  classical
  have h := φ.degree_add_fanMissing R.edge y
  simp only [R.dy,or_true,ite_true] at h
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  exact ⟨m,(mem_filter.mp hm).2⟩

/-- If a low leaf has no root-palette vacancy, its two vacancies
are exactly the colours of the other two low legs. -/
theorem other_two_missing (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G w y) 7)
    {β : Fin 7} (hβ : φ.Missing w β)
    (haβ : ¬ φ.Missing a β)
    (haM : ∀ m, φ.Missing y m → ¬ φ.Missing a m) :
    φ.Missing a (φ.colour R.legB) ∧ φ.Missing a (φ.colour R.legD) := by
  classical
  let M := φ.retainedMissing univ a
  have hsub : M ⊆ ({φ.colour R.legB,φ.colour R.legD} : Finset (Fin 7)) := by
    intro c hc'
    have hm := (mem_filter.mp hc').2
    rcases R.colour_cases hc φ hβ c with h | h | h
    · exact False.elim (haβ (h ▸ hm))
    · rw [R.common_triple hc φ] at h
      simp only [mem_insert,mem_singleton] at h
      rcases h with h | h | h
      · exact False.elim (hm R.legA.symm ((φ.symmetric R.legA.symm).trans h.symm))
      · exact mem_insert.mpr (.inl h)
      · exact mem_insert.mpr (.inr (mem_singleton.mpr h))
    · exact False.elim (haM c h hm)
  have hcount := φ.degree_add_fanMissing R.edge a
  have hay := (fanRoot_spoke_iff.mp R.legA).2
  simp only [R.legA.ne.symm,hay,or_self,ite_false,Nat.add_zero] at hcount
  have he : M = ({φ.colour R.legB,φ.colour R.legD} : Finset (Fin 7)) := by
    apply eq_of_subset_of_card_le hsub
    rw [card_pair (φ.proper R.legB R.legD R.bd)]
    change G.degree a + M.card = 7 at hcount
    have h := R.da
    omega
  have hb : φ.colour R.legB ∈ M := by rw [he]; simp
  have hd : φ.colour R.legD ∈ M := by rw [he]; simp
  exact ⟨(mem_filter.mp hb).2,(mem_filter.mp hd).2⟩

/-- Move a vacancy in the missing-y palette from a different low
leaf to the target leaf without altering either root star. -/
theorem transfer_missing_to_A (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G w y) 7) {m : Fin 7}
    (hmy : φ.Missing y m) (hmb : φ.Missing b m)
    (hac : φ.Missing a (φ.colour R.legB)) :
    ∃ ψ : ProperEdgeColouring (FanRoot G w y) 7,
      FixedStars φ ψ ∧ ψ.Missing a m := by
  classical
  by_cases hma : φ.Missing a m
  · exact ⟨φ,FixedStars.refl φ,hma⟩
  let c := φ.colour R.legB
  have hcR : c ∈ commonPresent φ := R.rotate.legA_common hc φ
  have hyw := R.common_root_link hc φ hmy hcR
  have hwb : (φ.twoColour m c).Reachable w b :=
    (show (φ.twoColour m c).Adj w b from ⟨R.legB,.inr rfl⟩).reachable
  have hyb := hyw.trans hwb
  have hay := (fanRoot_spoke_iff.mp R.legA).2
  have hby := (fanRoot_spoke_iff.mp R.legB).2
  have hbc : ¬ φ.Missing b c := fun h => h R.legB.symm (φ.symmetric R.legB.symm)
  have hsep : ¬ (φ.twoColour m c).Reachable a y := by
    intro h
    exact φ.three_kempe_ends_separate hby.symm hay.symm R.ab.symm
      (NearOrbit.endpoint_of_missing_present φ hmy (mem_filter.mp hcR).2.2)
      (NearOrbit.endpoint_of_missing_present φ hmb hbc)
      (NearOrbit.endpoint_of_present_missing φ hma hac) hyb h.symm
  have hsepW : ¬ (φ.twoColour m c).Reachable a w := fun h => hsep (h.trans hyw.symm)
  let ψ := φ.kempeSwap m c a
  exact ⟨ψ,fixedStars_of_separated φ hsepW hsep,
    (φ.missing_kempeSwap m c m a a SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hac)⟩

/-- A beta vacancy at a different leaf can first be exchanged for
a missing-y colour, then transferred to the target. -/
theorem transfer_beta_to_A (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G w y) 7)
    {β : Fin 7} (hβ : φ.Missing w β) (hbβ : φ.Missing b β)
    (hac : φ.Missing a (φ.colour R.legB)) :
    ∃ ψ : ProperEdgeColouring (FanRoot G w y) 7, FixedStars φ ψ ∧
      ∃ m, ψ.Missing y m ∧ ψ.Missing a m := by
  classical
  obtain ⟨m,hm⟩ := R.exists_y_missing φ
  let ρ := φ.kempeSwap β m b
  have h := R.beta_swap_fixed hc φ R.legB.ne.symm (fanRoot_spoke_iff.mp R.legB).2
    hβ hm (.inl hbβ)
  have hmb : ρ.Missing b m :=
    (φ.missing_kempeSwap β m m b b SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hbβ)
  have hcβ : φ.colour R.legB ≠ β := fun he => hβ R.legB he
  have hcm : φ.colour R.legB ≠ m := fun he => (mem_filter.mp (R.rotate.legA_common hc φ)).2.2 (he.symm ▸ hm)
  have hρac : ρ.Missing a (ρ.colour R.legB) := by
    rw [h.atW R.legB]
    exact missing_swap_fixed_colour φ β m _ b a hcβ hcm hac
  obtain ⟨ψ,h',ha⟩ := R.transfer_missing_to_A hc ρ (h.missingY.2 hm) hmb hρac
  exact ⟨ψ,h.trans h',m,h'.missingY.2 (h.missingY.2 hm),ha⟩

end FiveSaturation
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.FiveSaturation.FixedStars.trans
#print axioms Main7A2.AuditSpecial.FiveSaturation.beta_swap_fixed
#print axioms Main7A2.AuditSpecial.FiveSaturation.exists_y_missing
#print axioms Main7A2.AuditSpecial.FiveSaturation.other_two_missing
#print axioms Main7A2.AuditSpecial.FiveSaturation.transfer_missing_to_A
#print axioms Main7A2.AuditSpecial.FiveSaturation.transfer_beta_to_A
