import Main7A2.CollabPaperLibRoundRobin
import Mathlib.Data.Fintype.EquivFin

/-! Finite pairing conjugacy, to remove the round-robin labelling premise.
Source inspiration: PaperLib EdgeColoring/Factorization and the perfect-matching
involution interface. No external axioms, no enumeration. -/

namespace Main7A2.Collab.PaperLibRoundRobin
open Main7
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V]

def IsSmall (e : V ≃ Fin (Fintype.card V)) (f : V → V) (v : V) : Prop :=
  (e v).val < (e (f v)).val

theorem small_flip (e : V ≃ Fin (Fintype.card V)) (f : V → V)
    (hi : Function.Involutive f) (hf : ∀ v, f v≠v) (v : V) :
    IsSmall e f (f v) ↔ ¬ IsSmall e f v := by
  unfold IsSmall
  rw [hi v]
  have hn : (e (f v)).val≠(e v).val := fun h => hf v (e.injective (Fin.ext h))
  omega

def pairEquiv (e : V ≃ Fin (Fintype.card V)) (f : V → V)
    (hi : Function.Involutive f) (hf : ∀ v, f v≠v) :
    ({v // IsSmall e f v} × Bool) ≃ V where
  toFun p := if p.2 then f p.1.val else p.1.val
  invFun v := if h : IsSmall e f v then (⟨v,h⟩,false)
    else (⟨f v,(small_flip e f hi hf v).2 h⟩,true)
  left_inv p := by
    classical
    obtain ⟨⟨v,hv⟩,b⟩ := p
    cases b
    · simp [hv]
    · have h : ¬ IsSmall e f (f v) := fun hh => (small_flip e f hi hf v).1 hh hv
      simp [h,hi v]
  right_inv v := by
    classical
    by_cases h : IsSmall e f v
    · simp [h]
    · simp [h,hi v]

theorem pairEquiv_flip (e : V ≃ Fin (Fintype.card V)) (f : V → V)
    (hi : Function.Involutive f) (hf : ∀ v, f v≠v)
    (p : {v // IsSmall e f v} × Bool) :
    pairEquiv e f hi hf (p.1,!p.2)=f (pairEquiv e f hi hf p) := by
  rcases p with ⟨r,b⟩
  cases b <;> simp [pairEquiv,hi r.val]

/-- Any two fixed-point-free involutions on finite sets of equal
cardinality are conjugate by an equivalence. -/
theorem pair_conjugacy {W : Type*} [Fintype W]
    (f : V → V) (g : W → W) (hi : Function.Involutive f) (hj : Function.Involutive g)
    (hf : ∀ v, f v≠v) (hg : ∀ w, g w≠w)
    (hcard : Fintype.card V=Fintype.card W) :
    ∃ e : V ≃ W, ∀ v, e (f v)=g (e v) := by
  classical
  let ev := Fintype.equivFin V
  let ew := Fintype.equivFin W
  let A := {v // IsSmall ev f v}
  let B := {w // IsSmall ew g w}
  let p : A × Bool ≃ V := pairEquiv ev f hi hf
  let q : B × Bool ≃ W := pairEquiv ew g hj hg
  have hp := Fintype.card_congr p
  have hq := Fintype.card_congr q
  rw [Fintype.card_prod,Fintype.card_bool] at hp hq
  have hAB : Fintype.card A=Fintype.card B := by omega
  let r : A ≃ B := Fintype.equivOfCardEq hAB
  let E := p.symm.trans ((Equiv.prodCongr r (Equiv.refl Bool)).trans q)
  refine ⟨E,?_⟩
  intro v
  let z := p.symm v
  have hv : p z=v := p.apply_symm_apply v
  have hflip : p (z.1,!z.2)=f v := by
    change pairEquiv ev f hi hf (z.1,!z.2)=f v
    rw [pairEquiv_flip,show pairEquiv ev f hi hf z=v from hv]
  have hrev : p.symm (f v)=(z.1,!z.2) := by rw [←hflip]; exact p.symm_apply_apply _
  change q (r (p.symm (f v)).1,(p.symm (f v)).2)=g (q (r z.1,z.2))
  rw [hrev]
  exact pairEquiv_flip ew g hj hg (r z.1,z.2)

variable (m : ℕ)

theorem zeroPartner_involutive : Function.Involutive (zeroPartner m) := by
  rintro (_|x)
  · simp [zeroPartner]
  · by_cases hx : x=0
    · simp [zeroPartner,hx]
    · simp [zeroPartner,hx,neg_ne_zero.mpr hx]

theorem zeroPartner_ne (x : Carrier m) : zeroPartner m x≠x := by
  rcases x with _|x
  · simp [zeroPartner]
  · by_cases hx : x=0
    · simp [zeroPartner,hx]
    · simp only [zeroPartner,hx,if_false,ne_eq,Option.some.injEq]
      intro h
      have hz : (2:ZMod (2*m+1))*x=0 := by linear_combination -h
      exact hx (cancel_two m hz)

/-- Pairing certificate removes one colour from the complete-graph
round-robin palette. Works for arbitrary finite vertex types. -/
theorem colourable_of_nonadjacent_involution (G : SimpleGraph V)
    (hcard : Fintype.card V=2*m+2)
    (f : V → V) (hi : Function.Involutive f) (hf : ∀ v, f v≠v)
    (havoid : ∀ v, ¬G.Adj v (f v)) : HasKColouring G (2*m) := by
  have hc : Fintype.card V=Fintype.card (Carrier m) := by
    rw [hcard]
    simp [Carrier,ZMod.card]
  obtain ⟨e,he⟩ := pair_conjugacy f (zeroPartner m) hi
    (zeroPartner_involutive m) hf (zeroPartner_ne m) hc
  apply colourable_of_roundRobin_zero_avoiding m G e.toEmbedding
  intro v w hadj hh
  have hh' : e (f v)=e w := (he v).trans hh
  have hw := e.injective hh'
  exact havoid v (hw.symm ▸ hadj)

end
end Main7A2.Collab.PaperLibRoundRobin
#print axioms Main7A2.Collab.PaperLibRoundRobin.pair_conjugacy
#print axioms Main7A2.Collab.PaperLibRoundRobin.colourable_of_nonadjacent_involution
