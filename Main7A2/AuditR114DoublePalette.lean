import Main7A2.AuditR113PrivateTerminalC
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x s z : V}

/-- Normalize the two exterior vacancies into the two six-root
missing positions, protecting all common-present colours. -/
theorem normalize_double (hc : SevenCritical G) (e : G.Adj x s)
    (ds : G.degree s = 6) (dz : G.degree z = 5)
    (hzx : z ≠ x) (hzs : z ≠ s)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (hR : ∀ c ∈ commonPresent φ, ¬ φ.Missing z c) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x s) 7,
      GlobalStable φ ψ (φ.retainedMissing univ x ∪ φ.retainedMissing univ s) ∧
      ψ.retainedMissing univ z = φ.retainedMissing univ s := by
  classical
  let M := φ.retainedMissing univ x
  let N := φ.retainedMissing univ s
  let C := M ∪ N
  have hNc : N.card = 2 := by
    have h := φ.degree_add_fanMissing e s
    simp only [ds,or_true,ite_true] at h
    change 6 + N.card = 7+1 at h
    omega
  have hsub (χ : ProperEdgeColouring (FanRoot G x s) 7) (hs : GlobalStable φ χ C) :
      χ.retainedMissing univ z ⊆ C := by
    intro c hm
    by_contra hn
    have hR' : c ∈ commonPresent φ := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_,?_⟩
      · intro h; exact hn (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
      · intro h; exact hn (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact hR c hR' ((hs.2.2.2.2.2 z c hn).1 (mem_filter.mp hm).2)
  have step (χ : ProperEdgeColouring (FanRoot G x s) 7) (hs : GlobalStable φ χ C)
      (a : Fin 7) (ha : a ∈ N) :
      ∃ η : ProperEdgeColouring (FanRoot G x s) 7,
        GlobalStable φ η C ∧ η.Missing z a ∧
        (∀ b ∈ N, χ.Missing z b → η.Missing z b) := by
    by_cases h : χ.Missing z a
    · exact ⟨χ,hs,h,fun _ _ hb => hb⟩
    let U := χ.retainedMissing univ z
    have hUc : U.card = 2 := by rw [remote_missing_card e hzx hzs χ,dz]
    have hnot : ¬ U ⊆ N := by
      intro hUN
      have heq : U = N := eq_of_subset_of_card_le hUN (by omega)
      exact h (mem_filter.mp (heq.symm ▸ ha)).2
    obtain ⟨b,hbU,hbN⟩ := not_subset.mp hnot
    have hbM : b ∈ M := by
      rcases mem_union.mp (hsub χ hs hbU) with hb | hb
      · exact hb
      · exact False.elim (hbN hb)
    let D : Finset (Fin 7) := {a,b}
    obtain ⟨η,ht,haz,_⟩ := global_cross hc e χ hzx hzs
      (A := D) (a := a) (b := b) (by simp [D]) (by simp [D])
      (.inr ⟨(hs.2.1 a).2 (mem_filter.mp ha).2,
        (hs.1 b).2 (mem_filter.mp hbM).2⟩) (mem_filter.mp hbU).2
    have hDC : D ⊆ C := by
      intro c hc'
      simp only [D,mem_insert,mem_singleton] at hc'
      rcases hc' with rfl | rfl
      · exact mem_union_right _ ha
      · exact mem_union_left _ hbM
    have htC : GlobalStable χ η C :=
      ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1,
        fun u v f hf => ht.2.2.2.2.1 u v f (fun hh => hf (hDC hh)),
        fun v c hc' => ht.2.2.2.2.2 v c (fun hh => hc' (hDC hh))⟩
    refine ⟨η,global_stable_trans hs htC,haz,?_⟩
    intro c hc' hcz
    have hca : c ≠ a := fun he => h (he ▸ hcz)
    have hcb : c ≠ b := fun he => hbN (he ▸ hc')
    exact (ht.2.2.2.2.2 z c (by simp [D,hca,hcb])).2 hcz
  obtain ⟨a,b,hab,heN⟩ := card_eq_two.mp hNc
  have ha : a ∈ N := by rw [heN]; simp
  have hb : b ∈ N := by rw [heN]; simp
  obtain ⟨χ,hs,haz,_⟩ := step φ (global_stable_refl φ C) a ha
  obtain ⟨ψ,ht,hbz,hkeep⟩ := step χ hs b hb
  refine ⟨ψ,ht,?_⟩
  apply (eq_of_subset_of_card_le (s := N) (t := ψ.retainedMissing univ z) ?_ ?_).symm
  · intro c hc'
    rw [heN] at hc'
    simp only [mem_insert,mem_singleton] at hc'
    rcases hc' with he | he
    · subst c; exact mem_filter.mpr ⟨mem_univ _,hkeep a ha haz⟩
    · subst c; exact mem_filter.mpr ⟨mem_univ _,hbz⟩
  · rw [remote_missing_card e hzx hzs ψ,dz,hNc]

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.normalize_double
