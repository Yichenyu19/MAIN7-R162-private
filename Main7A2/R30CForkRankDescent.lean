import Main7A2.R30CForkCanonicalCover
import Main7A2.R30CForkPhysicalGoal

open Main7 Finset
namespace Main7A2.ForkOrbit
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y u t z : V}

theorem Frame.no_bad_of_rows (F : Frame G x y u t z)
    (hG : ¬ HasKColouring G 7) (hrows : ∀ r ∈ rows, rowOK r)
    (S : State) (hS : F.Real S) : ¬ S.Bad := by
  classical
  have descend (n : Nat) : ∀ U, F.Real U → U.Bad → chosen U →
      rank U = n → False := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hu hb hchosen hn
      obtain ⟨r,hr,he⟩ := List.mem_map.mp hchosen
      subst U
      have hrow := (hrows r hr).resolve_left (F.real_no_goal hG r.state hu)
      obtain ⟨K,hK,hreal⟩ := F.real_step hG hu r.A r.B hrow.1 r.pivot
      have hstep := hrow.2 K (Finset.mem_powerset.mpr (Finset.subset_univ K))
        hK (F.real_valid _ hreal)
      let W := r.state.next r.A r.B K
      obtain ⟨p,hp⟩ := repr_rename W
      have hreprReal : F.Real W.repr := by
        rw [hp]
        exact F.real_rename W hreal p
      have hreprBad : W.repr.Bad := by
        rw [hp]
        exact (rename_bad W p).2 hstep.1
      exact ih _ (hn ▸ hstep.2.2) _ hreprReal hreprBad hstep.2.1 rfl
  intro hb
  obtain ⟨p,hp⟩ := canonical_rename S
  have hr := F.real_rename S hS p
  have hv := F.real_valid _ hr
  have hb' := (rename_bad S p).2 hb
  exact descend _ _ hr hb' (canonical_covered _ hp hv hb') rfl

end Main7A2.ForkOrbit
#print axioms Main7A2.ForkOrbit.Frame.no_bad_of_rows
