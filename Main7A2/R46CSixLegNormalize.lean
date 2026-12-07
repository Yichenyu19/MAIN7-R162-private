import Main7A2.R46CRetainedArmGeneric
import Main7A2.R39CSixFourGoodNeighbours
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An exterior leg not using the unique common colour can be
normalised to a six-side missing colour, without altering the
centre star, the root palettes, or any common-colour edge. -/
theorem r46c_six_normalize_leg_y (hc : SevenCritical G)
    {x y u t : V} (R : SixFourRoot G x y)
    (hxt : x ≠ t) (hyt : y ≠ t) (ht : G.degree t ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {a b c : Fin 7}
    (P : QuarticPalette φ a b c)
    (d : (FanRoot G x y).Adj u t) (hd : φ.colour d ≠ c) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      QuarticPalette ψ a b c ∧
      (∀ p, ψ.Missing y p ↔ φ.Missing y p) ∧
      (∀ {v : V} (e : (FanRoot G x y).Adj y v), ψ.colour e = φ.colour e) ∧
      (∀ {v w : V} (e : (FanRoot G x y).Adj v w),
        φ.colour e = c → ψ.colour e = c) ∧ ψ.Missing y (ψ.colour d) := by
  classical
  by_cases hdy : φ.Missing y (φ.colour d)
  · exact ⟨φ,P,fun _ => Iff.rfl,fun _ => rfl,fun _ h => h,hdy⟩
  let k := φ.colour d
  have hkx := (R.coverage hc φ P.common hd).resolve_right hdy
  have finish (ρ : ProperEdgeColouring (FanRoot G x y) 7)
      (P' : QuarticPalette ρ a b c)
      (hy : ∀ p, ρ.Missing y p ↔ φ.Missing y p)
      (hs : ∀ {v : V} (e : (FanRoot G x y).Adj y v), ρ.colour e = φ.colour e)
      (he : ∀ {v w : V} (e : (FanRoot G x y).Adj v w), φ.colour e = c → ρ.colour e = c)
      (hcol : ρ.colour d = k) (hkx' : ρ.Missing x k)
      {p : Fin 7} (hp : ρ.Missing y p) (hpt : ρ.Missing t p) :
      ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
        QuarticPalette ψ a b c ∧
        (∀ p, ψ.Missing y p ↔ φ.Missing y p) ∧
        (∀ {v : V} (e : (FanRoot G x y).Adj y v), ψ.colour e = φ.colour e) ∧
        (∀ {v w : V} (e : (FanRoot G x y).Adj v w),
          φ.colour e = c → ψ.colour e = c) ∧ ψ.Missing y (ψ.colour d) := by
    obtain ⟨hx',hy'⟩ := five_six_exterior_outside_swap hc R.edge ρ hxt.symm hyt.symm hkx' hp (.inr hpt)
    let ψ := ρ.kempeSwap k p t
    have hX : ∀ q, ψ.Missing x q ↔ ρ.Missing x q :=
      fun q => ρ.missing_kempeSwap_of_not_reachable k p q t x hx'
    have hY : ∀ q, ψ.Missing y q ↔ ρ.Missing y q :=
      fun q => ρ.missing_kempeSwap_of_not_reachable k p q t y hy'
    have htu : (ρ.twoColour k p).Reachable t u :=
      (show (ρ.twoColour k p).Adj t u from ⟨d.symm,.inl ((ρ.symmetric d.symm).trans hcol)⟩).reachable
    have hd' : ψ.colour d = p := by
      rw [ρ.kempeSwap_colour_of_reachable k p d htu,hcol,Equiv.swap_apply_left]
    refine ⟨ψ,P'.transfer hX hY,fun q => (hY q).trans (hy q),
      fun e => (ρ.kempeSwap_colour_of_not_reachable k p e hy').trans (hs e),?_,?_⟩
    · intro v w e hc'
      have h := he e hc'
      by_cases hr : (ρ.twoColour k p).Reachable t v
      · rw [ρ.kempeSwap_colour_of_reachable k p e hr,h,
          Equiv.swap_apply_of_ne_of_ne hd.symm (P'.missing_y_ne hc hp).2.2.symm]
      · exact (ρ.kempeSwap_colour_of_not_reachable k p e hr).trans h
    · rw [hd']; exact (hY p).2 hp
  by_cases h : ∃ p, φ.Missing y p ∧ φ.Missing t p
  · obtain ⟨p,hp,hpt⟩ := h
    exact finish φ P (fun _ => Iff.rfl) (fun _ => rfl) (fun _ h => h) rfl hkx hp hpt
  obtain ⟨m,hmt,hmn⟩ := r39c_six_low_missing_avoiding R hxt hyt ht φ {c} (by simp)
  have hmc : m ≠ c := by simpa using hmn
  have hmk : m ≠ k := fun h => hmt d.symm ((φ.symmetric d.symm).trans h.symm)
  have hmx := (R.coverage hc φ P.common hmc).resolve_right (fun hh => h ⟨m,hh,hmt⟩)
  obtain ⟨p,hp,_⟩ := r39c_six_y_missing_avoiding R φ ∅ (by simp)
  have hkp : k ≠ p := by
    intro h
    apply hdy
    change φ.Missing y k
    rw [h]
    exact hp
  obtain ⟨ρ,hx,hy,hs,he,_,_,hpt⟩ :=
    quartic_exterior_swap hc R.edge hxt.symm hyt.symm φ hmx hp (.inl hmt)
  have hcol : ρ.colour d = k := he d hmk.symm hkp
  exact finish ρ (P.transfer hx hy) hy hs
    (fun e h => (he e (h.trans_ne hmc.symm) (h.trans_ne (P.missing_y_ne hc hp).2.2.symm)).trans h)
    hcol ((hx k).2 hkx) ((hy p).2 hp) (hpt.2 hmt)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r46c_six_normalize_leg_y
