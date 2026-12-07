import Main7A2.R25CPatchRerootExact
import Main7A2.AuditBetaRoot
import Main7A2.NearOrbitPhysicalSlots

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
variable {x y u s t : V} {β : Fin k}

/-- A genuine normalized three-edge arm, with a beta stem in the middle,
forces the remote endpoint's complete alpha/gamma component to contain
the first stem. This is the linkage used in the kite proof. -/
theorem beta_arm_forced_link (T : AuditBetaPath.BetaTable G x y β)
    (hG : ¬ HasKColouring G k)
    (hxy : x ≠ y) (hxu : x ≠ u) (hxs : x ≠ s) (hxt : x ≠ t)
    (e : (FanRoot G x y).Adj y u)
    (f : (FanRoot G x y).Adj u s)
    (g : (FanRoot G x y).Adj s t)
    (hf : T.col.colour f = β)
    (ha : T.col.Missing t (T.col.colour e))
    (hb : T.col.Missing t β)
    (hγβ : T.col.colour g ≠ β) :
    (T.col.twoColour (T.col.colour e) (T.col.colour g)).Reachable t y := by
  classical
  let α := T.col.colour e
  let γ := T.col.colour g
  have hαβ : α ≠ β := (T.missY β).2 rfl e
  have hαγ : α ≠ γ := fun h => ha g.symm ((T.col.symmetric g).symm.trans h.symm)
  by_contra hsep
  have hxu' : ¬ (T.col.twoColour α γ).Reachable t x := by
    intro h
    exact hxt (NearOrbit.isolated_of_two_missing T.col
      ((T.missX α).2 hαβ) ((T.missX γ).2 hγβ) h.symm).symm
  let ψ := T.col.kempeSwap α γ t
  have he : ψ.colour e = α := T.col.kempeSwap_colour_of_not_reachable α γ e hsep
  have hf' : ψ.colour f = β := by
    by_cases h : (T.col.twoColour α γ).Reachable t u
    · rw [T.col.kempeSwap_colour_of_reachable α γ f h,hf,
        Equiv.swap_apply_of_ne_of_ne hαβ.symm hγβ.symm]
    · rw [T.col.kempeSwap_colour_of_not_reachable α γ f h,hf]
  have hg' : ψ.colour g.symm = α := by
    rw [T.col.kempeSwap_colour_of_reachable α γ g.symm SimpleGraph.Reachable.rfl,
      ← T.col.symmetric g]
    exact Equiv.swap_apply_right α γ
  have hyβ : ψ.Missing y β :=
    (T.col.missing_kempeSwap_of_not_reachable α γ β t y hsep).2 ((T.missY β).2 rfl)
  have hxα : ψ.Missing x α :=
    (T.col.missing_kempeSwap_of_not_reachable α γ α t x hxu').2 ((T.missX α).2 hαβ)
  have htβ : ψ.Missing t β :=
    (T.col.missing_kempeSwap α γ β t t SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_of_ne_of_ne hαβ.symm hγβ.symm]; exact hb)
  let S : Set V := {y,u,s,t}
  have hslots : ∀ v ∈ S, ∀ q, q = α ∨ q = β →
      ψ.Missing v q ∨ ∃ w ∈ S, ∃ h : (FanRoot G x y).Adj v w, ψ.colour h = q := by
    intro v hv q hq
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl
    · exact Or.inr ⟨u,by simp [S],e,he⟩
    · exact Or.inl hyβ
    · exact Or.inr ⟨y,by simp [S],e.symm,(ψ.symmetric e).symm.trans he⟩
    · exact Or.inr ⟨s,by simp [S],f,hf'⟩
    · exact Or.inr ⟨t,by simp [S],g,(ψ.symmetric g).trans hg'⟩
    · exact Or.inr ⟨u,by simp [S],f.symm,(ψ.symmetric f).symm.trans hf'⟩
    · exact Or.inr ⟨s,by simp [S],g.symm,hg'⟩
    · exact Or.inl htβ
  have hlink := ψ.reachable_missing_of_uncolourable hG α β hxα hyβ
  have hm := NearOrbit.reachable_of_closed_slots ψ α β S hslots
    (show y ∈ S by simp [S]) hlink.symm
  simpa [S,hxy,hxu,hxs,hxt] using hm

end Main7A2
#print axioms Main7A2.beta_arm_forced_link
