import Main7A2.AuditR111PrivateIndexed
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x s z t : V} {n : Nat}
variable (w : Fin n → V)
variable (f : ∀ i, (FanRoot G x s).Adj x (w i))
variable (g : ∀ i, (FanRoot G x s).Adj z (w i))

/-- A prefix may terminate immediately at the private stem, or
reach it through one or two actual common support rows. -/
def PrivatePrefix (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t) (a : Fin 7) : Prop :=
  φ.colour l = a ∨
  (∃ i, φ.colour (f i) = a ∧ φ.colour (g i) = φ.colour l) ∨
  (∃ i j, i ≠ j ∧ φ.colour (f i) = a ∧
    φ.colour (g i) = φ.colour (f j) ∧ φ.colour (g j) = φ.colour l)

theorem private_prefix_impossible (hc : SevenCritical G) (e : G.Adj x s)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (htx : t ≠ x) (htz : t ≠ z) (hts : t ≠ s)
    (hpriv : ¬ G.Adj z t) (htw : ∀ i, t ≠ w i)
    (hw : Function.Injective w)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t)
    {a m : Fin 7} (hm : φ.Missing x m) (ha : φ.Missing s a)
    (haz : φ.Missing z a) (hmt : φ.Missing t m)
    (h : PrivatePrefix w f g φ l a) : False := by
  classical
  let A : Fin n → Fin 7 := fun i => φ.colour (f i)
  let B : Fin n → Fin 7 := fun i => φ.colour (g i)
  let d := φ.colour l
  have hd : d ≠ m := fun he => hm l he
  have hAd (i : Fin n) : A i ≠ d := φ.proper (f i) l (htw i).symm
  have hAm (i : Fin n) : A i ≠ m := fun he => hm (f i) he
  have hA : Function.Injective A := by
    intro i j he
    by_contra hn'
    exact φ.proper (f i) (f j) (fun h => hn' (hw h)) he
  rcases h with h | h | h
  · let ρ := Equiv.swap d m
    let τ : Equiv.Perm (Fin 7) := Equiv.refl _
    apply reverse_private_index_rows w f g hc e hzx hzs hn htx htz hts hpriv htw
      φ ∅ l ρ τ hm ha haz hmt ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [ρ,d] using h
    · exact Equiv.swap_apply_left _ _
    · simp
    · simp
    · intro c hcm hcd _
      exact Equiv.swap_apply_of_ne_of_ne hcd hcm
    · intros; rfl
  · obtain ⟨i,hi,hib⟩ := h
    change A i = a at hi
    change B i = d at hib
    let τ := Equiv.swap (A i) d
    let ρ := τ.trans (Equiv.swap (A i) m)
    have hρi : ρ (A i) = d := by
      simp [ρ,τ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (hAd i).symm hd]
    have hρd : ρ d = m := by simp [ρ,τ,Equiv.trans_apply]
    have hρm : ρ m = A i := by
      simp [ρ,τ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (hAm i).symm hd.symm]
    apply reverse_private_index_rows w f g hc e hzx hzs hn htx htz hts hpriv htw
      φ {i} l ρ τ hm ha haz hmt (hρm.trans hi) hρd ?_ ?_ ?_ ?_
    · intro j hj
      have he := mem_singleton.mp hj
      subst j
      exact hρi.trans hib.symm
    · intro j hj
      have he := mem_singleton.mp hj
      subst j
      change τ (B i) = A i
      rw [hib]
      exact Equiv.swap_apply_right _ _
    · intro c hcm hcd hf
      have hci : c ≠ A i := hf i (by simp)
      change c ≠ d at hcd
      change Equiv.swap (A i) m (Equiv.swap (A i) d c) = c
      rw [Equiv.swap_apply_of_ne_of_ne hci hcd,Equiv.swap_apply_of_ne_of_ne hci hcm]
    · intro c hca hg
      exact Equiv.swap_apply_of_ne_of_ne (by rw [hi]; exact hca)
        (by rw [← hib]; exact hg i (by simp))
  · obtain ⟨i,j,hij,hi,hijc,hjb⟩ := h
    change A i = a at hi
    change B i = A j at hijc
    change B j = d at hjb
    have h1 : A i ≠ A j := fun he => hij (hA he)
    let σ := (Equiv.swap (A i) (A j)).trans (Equiv.swap (A i) d)
    let τ := σ.symm
    let ρ := σ.trans (Equiv.swap (A i) m)
    have hσi : σ (A i) = A j := by
      simp [σ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne h1.symm (hAd j)]
    have hσj : σ (A j) = d := by simp [σ,Equiv.trans_apply]
    have hσd : σ d = A i := by
      simp [σ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (hAd i).symm (hAd j).symm]
    have hσm : σ m = m := by
      simp [σ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (hAm i).symm (hAm j).symm,
        Equiv.swap_apply_of_ne_of_ne (hAm i).symm hd.symm]
    have hρi : ρ (A i) = A j := by
      simp [ρ,hσi,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne h1.symm (hAm j)]
    have hρj : ρ (A j) = d := by
      simp [ρ,hσj,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (hAd i).symm hd]
    have hρd : ρ d = m := by simp [ρ,hσd,Equiv.trans_apply]
    have hρm : ρ m = A i := by simp [ρ,hσm,Equiv.trans_apply]
    apply reverse_private_index_rows w f g hc e hzx hzs hn htx htz hts hpriv htw
      φ {i,j} l ρ τ hm ha haz hmt (hρm.trans hi) hρd ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with he | he
      · subst k; exact hρi.trans hijc.symm
      · subst k; exact hρj.trans hjb.symm
    · intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with he | he
      · subst k
        change σ.symm (B i) = A i
        rw [hijc,← hσi,Equiv.symm_apply_apply]
      · subst k
        change σ.symm (B j) = A j
        rw [hjb,← hσj,Equiv.symm_apply_apply]
    · intro c hcm hcd hf
      have hci : c ≠ A i := hf i (by simp)
      have hcj : c ≠ A j := hf j (by simp)
      change c ≠ d at hcd
      change Equiv.swap (A i) m (Equiv.swap (A i) d (Equiv.swap (A i) (A j) c)) = c
      rw [Equiv.swap_apply_of_ne_of_ne hci hcj,Equiv.swap_apply_of_ne_of_ne hci hcd,
        Equiv.swap_apply_of_ne_of_ne hci hcm]
    · intro c hca hg
      have hci : c ≠ A i := by rw [hi]; exact hca
      have hcj : c ≠ A j := by rw [← hijc]; exact hg i (by simp)
      have hcd : c ≠ d := by rw [← hjb]; exact hg j (by simp)
      change σ.symm c = c
      apply σ.injective
      rw [Equiv.apply_symm_apply]
      symm
      simp [σ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hci hcj,
        Equiv.swap_apply_of_ne_of_ne hci hcd]

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.private_prefix_impossible
