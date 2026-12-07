import Main7A2.AuditR110LocalPermutations
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x s z : V}
variable (w : Fin 3 → V)
variable (f : ∀ i, (FanRoot G x s).Adj x (w i))
variable (g : ∀ i, (FanRoot G x s).Adj z (w i))

/-- Transfer selected indexed rows to the actual physical vertex set.
The two exceptional colours are the final vacancy at x and the
initial vacancy at z. -/
theorem reverse_index_rows (hc : SevenCritical G) (e : G.Adj x s)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (hw : Function.Injective w) (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (I : Finset (Fin 3)) (ρ : Equiv.Perm (Fin 7))
    {a m : Fin 7} (hm : φ.Missing x m) (ha : φ.Missing s a)
    (haz : φ.Missing z a) (hρ : ρ m = a)
    (hrow : ∀ i ∈ I, ρ (φ.colour (f i)) = φ.colour (g i))
    (hfixX : ∀ c, c ≠ m → (∀ i ∈ I, c ≠ φ.colour (f i)) → ρ c = c)
    (hfixZ : ∀ c, c ≠ a → (∀ i ∈ I, c ≠ φ.colour (g i)) → ρ.symm c = c) : False := by
  classical
  let S := I.image w
  have hxS : x ∉ S := by
    intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact (f i).ne he.symm
  have hzS : z ∉ S := by
    intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact (g i).ne he.symm
  have hsS : s ∉ S := by
    intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact (fanRoot_adj_iff.mp (f i)).2 (by rw [he])
  let ix (v : V) (hv : v ∈ S) : Fin 3 := Classical.choose (mem_image.mp hv)
  have ix_mem (v : V) (hv : v ∈ S) : ix v hv ∈ I :=
    (Classical.choose_spec (mem_image.mp hv)).1
  have ix_eq (v : V) (hv : v ∈ S) : w (ix v hv) = v :=
    (Classical.choose_spec (mem_image.mp hv)).2
  let F (v : V) (hv : v ∈ S) : (FanRoot G x s).Adj x v := ix_eq v hv ▸ f (ix v hv)
  let J (v : V) (hv : v ∈ S) : (FanRoot G x s).Adj z v := ix_eq v hv ▸ g (ix v hv)
  have Fcol (v : V) (hv : v ∈ S) : φ.colour (F v hv) = φ.colour (f (ix v hv)) := by
    generalize h : ix v hv = i
    have he : w i = v := h ▸ ix_eq v hv
    subst v
    rfl
  have Jcol (v : V) (hv : v ∈ S) : φ.colour (J v hv) = φ.colour (g (ix v hv)) := by
    generalize h : ix v hv = i
    have he : w i = v := h ▸ ix_eq v hv
    subst v
    rfl
  apply reverse_rows hc e hzx hzs hn S hxS hzS hsS F J φ ρ
    (fun v hv => by rw [Fcol v hv,Jcol v hv]; exact hrow _ (ix_mem v hv)) ?_ ?_ hm ha hρ
  · intro v hv hn
    apply hfixX _ (fun he => hm hv he)
    intro i hi he
    have hne : v ≠ w i := fun h => hn (mem_image.mpr ⟨i,hi,h.symm⟩)
    exact φ.proper hv (f i) hne he
  · intro v hv hn
    apply hfixZ _ (fun he => haz hv he)
    intro i hi he
    have hne : v ≠ w i := fun h => hn (mem_image.mpr ⟨i,hi,h.symm⟩)
    exact φ.proper hv (g i) hne he

theorem ready_impossible (hc : SevenCritical G) (e : G.Adj x s)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (hw : Function.Injective w) (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (h : Ready w f g φ) : False := by
  classical
  let a : Fin 3 → Fin 7 := fun i => φ.colour (f i)
  let b : Fin 3 → Fin 7 := fun i => φ.colour (g i)
  have ha : Function.Injective a := by
    intro i j he
    by_contra hne
    exact φ.proper (f i) (f j) (fun h => hne (hw h)) he
  rcases h with h | h | h
  · obtain ⟨i,hs,hz,hx⟩ := h
    let ρ := Equiv.swap (a i) (b i)
    have hai : a i ≠ b i := fun he => hx (f i) he
    apply reverse_index_rows w f g hc e hzx hzs hn hw φ {i} ρ hx hs hz
      (by simp [ρ,b,a]) ?_ ?_ ?_
    · intro j hj
      have hj' := mem_singleton.mp hj
      subst j
      exact Equiv.swap_apply_left _ _
    · intro c hm hf
      exact Equiv.swap_apply_of_ne_of_ne (hf i (by simp)) hm
    · intro c hm hf
      change Equiv.swap (a i) (b i) c = c
      exact Equiv.swap_apply_of_ne_of_ne hm (hf i (by simp))
  · obtain ⟨i,j,hij,hs,hz,hijc,hx⟩ := h
    change b i = a j at hijc
    let m := b j
    have h1 : a i ≠ a j := fun he => hij (ha he)
    have h2 : a i ≠ m := fun he => hx (f i) he
    have h3 : a j ≠ m := fun he => hx (f j) he
    let ρ := (Equiv.swap (a i) (a j)).trans (Equiv.swap (a i) m)
    have hρi : ρ (a i) = a j := by
      simp [ρ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne h1.symm h3]
    have hρj : ρ (a j) = m := by simp [ρ,Equiv.trans_apply]
    have hρm : ρ m = a i := by
      simp [ρ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne h2.symm h3.symm]
    have fix (c : Fin 7) (hi : c ≠ a i) (hj : c ≠ a j) (hm : c ≠ m) : ρ c = c := by
      simp [ρ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hi hj,Equiv.swap_apply_of_ne_of_ne hi hm]
    apply reverse_index_rows w f g hc e hzx hzs hn hw φ {i,j} ρ hx hs hz hρm ?_ ?_ ?_
    · intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with he | he
      · subst k; exact hρi.trans hijc.symm
      · subst k; exact hρj
    · intro c hm hf
      exact fix c (hf i (by simp)) (hf j (by simp)) hm
    · intro c hi hg
      apply ρ.injective
      rw [Equiv.apply_symm_apply]
      exact (fix c hi (by rw [← hijc]; exact hg i (by simp)) (hg j (by simp))).symm
  · obtain ⟨i,j,k,hij,hik,hjk,hs,hz,hijc,hjkc,hx⟩ := h
    change b i = a j at hijc
    change b j = a k at hjkc
    let m := b k
    have h1 : a i ≠ a j := fun he => hij (ha he)
    have h2 : a i ≠ a k := fun he => hik (ha he)
    have h3 : a j ≠ a k := fun he => hjk (ha he)
    have h4 : a i ≠ m := fun he => hx (f i) he
    have h5 : a j ≠ m := fun he => hx (f j) he
    have h6 : a k ≠ m := fun he => hx (f k) he
    let ρ := ((Equiv.swap (a i) (a j)).trans (Equiv.swap (a i) (a k))).trans (Equiv.swap (a i) m)
    have hρi : ρ (a i) = a j := by
      simp [ρ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne h1.symm h3,
        Equiv.swap_apply_of_ne_of_ne h1.symm h5]
    have hρj : ρ (a j) = a k := by
      simp [ρ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne h2.symm h6]
    have hρk : ρ (a k) = m := by
      simp [ρ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne h2.symm h3.symm]
    have hρm : ρ m = a i := by
      simp [ρ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne h4.symm h5.symm,
        Equiv.swap_apply_of_ne_of_ne h4.symm h6.symm]
    have fix (c : Fin 7) (hi : c ≠ a i) (hj : c ≠ a j) (hk : c ≠ a k) (hm : c ≠ m) :
        ρ c = c := by
      simp [ρ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hi hj,
        Equiv.swap_apply_of_ne_of_ne hi hk,Equiv.swap_apply_of_ne_of_ne hi hm]
    apply reverse_index_rows w f g hc e hzx hzs hn hw φ {i,j,k} ρ hx hs hz hρm ?_ ?_ ?_
    · intro l hl
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with he | he | he
      · subst l; exact hρi.trans hijc.symm
      · subst l; exact hρj.trans hjkc.symm
      · subst l; exact hρk
    · intro c hm hf
      exact fix c (hf i (by simp)) (hf j (by simp)) (hf k (by simp)) hm
    · intro c hi hg
      apply ρ.injective
      rw [Equiv.apply_symm_apply]
      exact (fix c hi (by rw [← hijc]; exact hg i (by simp))
        (by rw [← hjkc]; exact hg j (by simp)) (hg k (by simp))).symm
include f g in

theorem three_common_no_root_vacancy (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (hw : Function.Injective w) (φ : ProperEdgeColouring (FanRoot G x s) 7)
    {c : Fin 7} (h : φ.Missing z c) :
    c ∈ commonPresent φ := by
  classical
  by_contra hn'
  have hh : φ.Missing x c ∨ φ.Missing s c := by
    by_cases hx : φ.Missing x c
    · exact .inl hx
    · exact .inr (by by_contra hs; exact hn' (mem_filter.mpr ⟨mem_univ _,hx,hs⟩))
  obtain ⟨ψ,hψ⟩ := prepare_three_common w f g hc e dx ds hzx hzs hw φ ⟨c,h,hh⟩
  exact ready_impossible w f g hc e hzx hzs hn hw ψ hψ

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.reverse_index_rows
#print axioms Main7A2.AuditSpecial.ProtectedRouting.ready_impossible
#print axioms Main7A2.AuditSpecial.ProtectedRouting.three_common_no_root_vacancy
