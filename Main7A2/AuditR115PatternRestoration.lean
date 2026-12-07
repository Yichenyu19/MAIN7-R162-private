import Main7A2.AuditR115SplitIndexed
import Main7A2.AuditR115DetachedPrefix
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x s z t : V}
variable (w : Fin 2 → V)
variable (f : ∀ i, (FanRoot G x s).Adj x (w i))
variable (g : ∀ i, (FanRoot G x s).Adj z (w i))

/-- Three disjoint double-path patterns, realised on actual edges. -/
theorem detached_pattern_restore (hc : SevenCritical G) (e : G.Adj x s)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (htx : t ≠ x) (htz : t ≠ z) (hts : t ≠ s)
    (hpriv : ¬ G.Adj z t) (hw : Function.Injective w)
    (htw : ∀ i, t ≠ w i)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t)
    {a r : Fin 7} (ha : φ.Missing s a) (haz : φ.Missing z a)
    (hrt : φ.Missing t r) (hrz : φ.Missing z r)
    (i j : Fin 2) (hij : i ≠ j)
    (hri : φ.colour (f i) = r)
    (hcase :
       (φ.colour l = a ∧ φ.Missing x (φ.colour (g i))) ∨
       (φ.colour l = a ∧ φ.colour (g i) = φ.colour (f j) ∧ φ.Missing x (φ.colour (g j))) ∨
       (φ.colour (f j) = a ∧ φ.colour (g j) = φ.colour l ∧ φ.Missing x (φ.colour (g i)))) :
    False := by
  classical
  let A : Fin 2 → Fin 7 := fun i => φ.colour (f i)
  let B : Fin 2 → Fin 7 := fun i => φ.colour (g i)
  let p := φ.colour l
  change A i = r at hri
  have hAi : A i ≠ A j := φ.proper (f i) (f j) (fun he => hij (hw he))
  have hpi : p ≠ A i := φ.proper l (f i) (htw i)
  have hpj : p ≠ A j := φ.proper l (f j) (htw j)
  have hmr (m : Fin 7) (hm : φ.Missing x m) :
      m ≠ A i ∧ m ≠ A j ∧ m ≠ p :=
    ⟨fun he => hm (f i) he.symm,fun he => hm (f j) he.symm,fun he => hm l he.symm⟩
  rcases hcase with ⟨hpa,hm⟩ | ⟨hpa,hijc,hm⟩ | ⟨hja,hjp,hm⟩
  · change p = a at hpa
    let m := B i
    have hm' := hmr m hm
    let ρ := (Equiv.swap p (A i)).trans (Equiv.swap p m)
    let τ := Equiv.swap (A i) m
    apply reverse_split_index_rows w f g hc e hzx hzs hn htx htz hts hpriv htw φ {i} l ρ τ
      hm ha haz hrt hrz ?_ ?_ ?_ ?_ ?_ ?_
    · change ρ m = a
      simp only [ρ,Equiv.trans_apply,Equiv.swap_apply_def]
      grind
    · change ρ p = r
      simp only [ρ,Equiv.trans_apply,Equiv.swap_apply_def]
      grind
    · intro k hk
      have he := mem_singleton.mp hk
      subst k
      change ρ (A i) = m
      simp only [ρ,Equiv.trans_apply,Equiv.swap_apply_def]
      grind
    · intro k hk
      have he := mem_singleton.mp hk
      subst k
      change τ m = A i
      exact Equiv.swap_apply_right _ _
    · intro c hcm hcp hf
      have hci : c ≠ A i := hf i (by simp)
      change c ≠ m at hcm
      change c ≠ p at hcp
      simp only [ρ,Equiv.trans_apply,Equiv.swap_apply_def]
      grind
    · intro c hca hcr hg
      have hcm : c ≠ m := hg i (by simp)
      change τ c = c
      exact Equiv.swap_apply_of_ne_of_ne (by rw [hri]; exact hcr) hcm
  · change p = a at hpa
    change B i = A j at hijc
    let m := B j
    have hm' := hmr m hm
    let ρ := ((Equiv.swap p (A i)).trans (Equiv.swap p (A j))).trans (Equiv.swap p m)
    let τ := (Equiv.swap (A i) m).trans (Equiv.swap (A i) (A j))
    apply reverse_split_index_rows w f g hc e hzx hzs hn htx htz hts hpriv htw φ {i,j} l ρ τ
      hm ha haz hrt hrz ?_ ?_ ?_ ?_ ?_ ?_
    · change ρ m = a
      simp only [ρ,Equiv.trans_apply,Equiv.swap_apply_def]
      grind
    · change ρ p = r
      simp only [ρ,Equiv.trans_apply,Equiv.swap_apply_def]
      grind
    · intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with he | he
      · subst k
        change ρ (A i) = B i
        rw [hijc]
        simp only [ρ,Equiv.trans_apply,Equiv.swap_apply_def]
        grind
      · subst k
        change ρ (A j) = m
        simp only [ρ,Equiv.trans_apply,Equiv.swap_apply_def]
        grind
    · intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with he | he
      · subst k
        change τ (B i) = A i
        rw [hijc]
        simp only [τ,Equiv.trans_apply,Equiv.swap_apply_def]
        grind
      · subst k
        change τ m = A j
        simp only [τ,Equiv.trans_apply,Equiv.swap_apply_def]
        grind
    · intro c hcm hcp hf
      have hci : c ≠ A i := hf i (by simp)
      have hcj : c ≠ A j := hf j (by simp)
      change c ≠ m at hcm
      change c ≠ p at hcp
      simp only [ρ,Equiv.trans_apply,Equiv.swap_apply_def]
      grind
    · intro c hca hcr hg
      have hcj : c ≠ A j := by rw [← hijc]; exact hg i (by simp)
      have hcm : c ≠ m := hg j (by simp)
      have hci : c ≠ A i := by rw [hri]; exact hcr
      simp only [τ,Equiv.trans_apply,Equiv.swap_apply_def]
      grind
  · change A j = a at hja
    change B j = p at hjp
    let m := B i
    have hm' := hmr m hm
    let ρ := ((Equiv.swap (A j) p).trans (Equiv.swap (A j) (A i))).trans (Equiv.swap (A j) m)
    let τ := (Equiv.swap (A j) p).trans (Equiv.swap (A i) m)
    apply reverse_split_index_rows w f g hc e hzx hzs hn htx htz hts hpriv htw φ {i,j} l ρ τ
      hm ha haz hrt hrz ?_ ?_ ?_ ?_ ?_ ?_
    · change ρ m = a
      simp only [ρ,Equiv.trans_apply,Equiv.swap_apply_def]
      grind
    · change ρ p = r
      simp only [ρ,Equiv.trans_apply,Equiv.swap_apply_def]
      grind
    · intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with he | he
      · subst k
        change ρ (A i) = m
        simp only [ρ,Equiv.trans_apply,Equiv.swap_apply_def]
        grind
      · subst k
        change ρ (A j) = B j
        rw [hjp]
        simp only [ρ,Equiv.trans_apply,Equiv.swap_apply_def]
        grind
    · intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with he | he
      · subst k
        change τ m = A i
        simp only [τ,Equiv.trans_apply,Equiv.swap_apply_def]
        grind
      · subst k
        change τ (B j) = A j
        rw [hjp]
        simp only [τ,Equiv.trans_apply,Equiv.swap_apply_def]
        grind
    · intro c hcm hcp hf
      have hci : c ≠ A i := hf i (by simp)
      have hcj : c ≠ A j := hf j (by simp)
      change c ≠ m at hcm
      change c ≠ p at hcp
      simp only [ρ,Equiv.trans_apply,Equiv.swap_apply_def]
      grind
    · intro c hca hcr hg
      have hcp : c ≠ p := by rw [← hjp]; exact hg j (by simp)
      have hcm : c ≠ m := hg i (by simp)
      have hci : c ≠ A i := by rw [hri]; exact hcr
      have hcj : c ≠ A j := by rw [hja]; exact hca
      simp only [τ,Equiv.trans_apply,Equiv.swap_apply_def]
      grind

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.detached_pattern_restore
