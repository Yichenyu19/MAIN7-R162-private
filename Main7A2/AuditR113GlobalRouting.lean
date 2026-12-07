import Main7A2.AuditR112ActualPrivatePrefix
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z : V}

def GlobalStable (φ ψ : ProperEdgeColouring (FanRoot G x y) 7) (A : Finset (Fin 7)) : Prop :=
  (∀ c, ψ.Missing x c ↔ φ.Missing x c) ∧
  (∀ c, ψ.Missing y c ↔ φ.Missing y c) ∧
  (∀ v (e : (FanRoot G x y).Adj x v), ψ.colour e = φ.colour e) ∧
  (∀ v (e : (FanRoot G x y).Adj y v), ψ.colour e = φ.colour e) ∧
  (∀ u v (e : (FanRoot G x y).Adj u v), φ.colour e ∉ A → ψ.colour e = φ.colour e) ∧
  (∀ v c, c ∉ A → (ψ.Missing v c ↔ φ.Missing v c))

theorem global_stable_refl (φ : ProperEdgeColouring (FanRoot G x y) 7) (A : Finset (Fin 7)) :
    GlobalStable φ φ A :=
  ⟨fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ _ _ => rfl,fun _ _ _ => Iff.rfl⟩

theorem global_stable_trans {φ ψ χ : ProperEdgeColouring (FanRoot G x y) 7} {A : Finset (Fin 7)}
    (h : GlobalStable φ ψ A) (h' : GlobalStable ψ χ A) : GlobalStable φ χ A :=
  ⟨fun c => (h'.1 c).trans (h.1 c),fun c => (h'.2.1 c).trans (h.2.1 c),
    fun v e => (h'.2.2.1 v e).trans (h.2.2.1 v e),
    fun v e => (h'.2.2.2.1 v e).trans (h.2.2.2.1 v e),
    fun u v e he => (h'.2.2.2.2.1 u v e (by rw [h.2.2.2.2.1 u v e he]; exact he)).trans
      (h.2.2.2.2.1 u v e he),
    fun v c hc => (h'.2.2.2.2.2 v c hc).trans (h.2.2.2.2.2 v c hc)⟩

/-- One actual protected exchange, with either orientation of the
two root deficit palettes. All edges outside A stay fixed. -/
theorem global_cross (hc : SevenCritical G) (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hzx : z ≠ x) (hzy : z ≠ y) {A : Finset (Fin 7)} {a b : Fin 7}
    (ha : a ∈ A) (hb : b ∈ A)
    (hr : (φ.Missing x a ∧ φ.Missing y b) ∨ (φ.Missing y a ∧ φ.Missing x b))
    (hv : φ.Missing z b) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      GlobalStable φ ψ A ∧ ψ.Missing z a ∧
      (∀ v (f : (FanRoot G x y).Adj z v),
        ψ.colour f = Equiv.swap a b (φ.colour f)) := by
  classical
  have hcomm : φ.twoColour a b = φ.twoColour b a := by
    ext u v
    constructor <;> rintro ⟨f,hf⟩ <;> exact ⟨f,hf.symm⟩
  have hsep : ¬ (φ.twoColour a b).Reachable z x ∧ ¬ (φ.twoColour a b).Reachable z y := by
    rcases hr with hh | hh
    · exact five_six_exterior_outside_swap hc e φ hzx hzy hh.1 hh.2 (.inr hv)
    · rw [hcomm]
      exact five_six_exterior_outside_swap hc e φ hzx hzy hh.2 hh.1 (.inl hv)
  let ψ := φ.kempeSwap a b z
  refine ⟨ψ,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro c
    exact φ.missing_kempeSwap_of_not_reachable a b c z x hsep.1
  · intro c
    exact φ.missing_kempeSwap_of_not_reachable a b c z y hsep.2
  · intro v f
    exact φ.kempeSwap_colour_of_not_reachable a b f hsep.1
  · intro v f
    exact φ.kempeSwap_colour_of_not_reachable a b f hsep.2
  · intro u v f hf
    have hfa : φ.colour f ≠ a := fun he => hf (he.symm ▸ ha)
    have hfb : φ.colour f ≠ b := fun he => hf (he.symm ▸ hb)
    by_cases h : (φ.twoColour a b).Reachable z u
    · rw [show ψ.colour f = Equiv.swap a b (φ.colour f) from
        φ.kempeSwap_colour_of_reachable a b f h,Equiv.swap_apply_of_ne_of_ne hfa hfb]
    · exact φ.kempeSwap_colour_of_not_reachable a b f h
  · intro v c h
    have hca : c ≠ a := fun he => h (he.symm ▸ ha)
    have hcb : c ≠ b := fun he => h (he.symm ▸ hb)
    by_cases hr : (φ.twoColour a b).Reachable z v
    · exact (φ.missing_kempeSwap a b c z v hr).trans
        (by rw [Equiv.swap_apply_of_ne_of_ne hca hcb])
    · exact φ.missing_kempeSwap_of_not_reachable a b c z v hr
  · exact (φ.missing_kempeSwap a b a z z SimpleGraph.Reachable.rfl).2 (by simp [hv])
  · intro v f
    exact φ.kempeSwap_colour_of_reachable a b f SimpleGraph.Reachable.rfl

/-- Route a vacancy to any desired position of a nonempty sub-bipartition.
At most two physical Kempe exchanges; no edge outside its palette changes. -/
theorem global_route_vacancy (hc : SevenCritical G) (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hzx : z ≠ x) (hzy : z ≠ y) {A B : Finset (Fin 7)}
    (hA : ∀ a ∈ A, φ.Missing x a) (hB : ∀ b ∈ B, φ.Missing y b)
    (ha : A.Nonempty) (hb : B.Nonempty)
    {c : Fin 7} (hc' : c ∈ A ∪ B) (hv : ∃ v ∈ A ∪ B, φ.Missing z v) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      GlobalStable φ ψ (A ∪ B) ∧ ψ.Missing z c := by
  classical
  by_cases hm : φ.Missing z c
  · exact ⟨φ,global_stable_refl φ _,hm⟩
  obtain ⟨v,hvAB,hv⟩ := hv
  rcases mem_union.mp hc' with hcA | hcB
  · rcases mem_union.mp hvAB with hvA | hvB
    · obtain ⟨b,hb'⟩ := hb
      obtain ⟨ψ,hs,hbz,_⟩ := global_cross hc e φ hzx hzy (mem_union_right A hb') hvAB
        (.inr ⟨hB b hb',hA v hvA⟩) hv
      obtain ⟨χ,ht,hcz,_⟩ := global_cross hc e ψ hzx hzy hc' (mem_union_right A hb')
        (.inl ⟨(hs.1 c).2 (hA c hcA),(hs.2.1 b).2 (hB b hb')⟩) hbz
      exact ⟨χ,global_stable_trans hs ht,hcz⟩
    · obtain ⟨ψ,hs,hcz,_⟩ := global_cross hc e φ hzx hzy hc' hvAB
        (.inl ⟨hA c hcA,hB v hvB⟩) hv
      exact ⟨ψ,hs,hcz⟩
  · rcases mem_union.mp hvAB with hvA | hvB
    · obtain ⟨ψ,hs,hcz,_⟩ := global_cross hc e φ hzx hzy hc' hvAB
        (.inr ⟨hB c hcB,hA v hvA⟩) hv
      exact ⟨ψ,hs,hcz⟩
    · obtain ⟨a,ha'⟩ := ha
      obtain ⟨ψ,hs,haz,_⟩ := global_cross hc e φ hzx hzy (mem_union_left B ha') hvAB
        (.inl ⟨hA a ha',hB v hvB⟩) hv
      obtain ⟨χ,ht,hcz,_⟩ := global_cross hc e ψ hzx hzy hc' (mem_union_left B ha')
        (.inr ⟨(hs.2.1 c).2 (hB c hcB),(hs.1 a).2 (hA a ha')⟩) haz
      exact ⟨χ,global_stable_trans hs ht,hcz⟩

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.global_stable_trans
#print axioms Main7A2.AuditSpecial.ProtectedRouting.global_cross
#print axioms Main7A2.AuditSpecial.ProtectedRouting.global_route_vacancy
