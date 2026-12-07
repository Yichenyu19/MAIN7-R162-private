import Main7A2.CollabPrivateZeroFanFinish
import Main7A2.CollabPrivateCommonLock
import Main7A2.AuditR115DoubleClosed
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x s z t q : V}
variable (w : Fin 2 → V)
variable (f : ∀ i, (FanRoot G x s).Adj x (w i))
variable (g : ∀ i, (FanRoot G x s).Adj z (w i))
include f g

/-- Once the double-overlap case is closed, a positive table
cannot have its private six-terminal missing an unused R colour. -/
theorem collab_positive_unused_R (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6) (dz : G.degree z = 5) (dt : G.degree t = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (htx : t ≠ x) (htz : t ≠ z) (hts : t ≠ s)
    (hpriv : ¬ G.Adj z t) (hw : Function.Injective w)
    (htw : ∀ i, t ≠ w i) (hqw : ∀ i, q ≠ w i) (htq : t ≠ q)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t) (j : (FanRoot G x s).Adj x q)
    (hv : ∃ c, φ.Missing z c ∧ (φ.Missing x c ∨ φ.Missing s c))
    {r : Fin 7} (hr : r ∈ commonPresent φ) (hrt : φ.Missing t r) :
    ¬ φ.Missing z r := by
  classical
  intro hrz
  obtain ⟨δ,hδ,hδC⟩ := hv
  let M := φ.retainedMissing univ x
  have hMc : M.card = 3 := by
    have h := φ.degree_add_fanMissing e x
    simp only [dx,true_or,ite_true] at h
    change 5 + M.card = 8 at h
    omega
  obtain ⟨m,hm,hmδ⟩ := exists_mem_notMem_of_card_lt_card
    (show ({δ}:Finset (Fin 7)).card < M.card by simp; omega)
  have hmδ' : δ ≠ m := fun h => hmδ (by simp [h])
  obtain ⟨ψ,hmz,hmx,hδz,hδroot⟩ := collab_unused_common_to_double w f g hc e dx ds hzx hzs hn
    htx htz hts hpriv hw htw hqw htq φ l j hr hrt hrz (mem_filter.mp hm).2 hδ hδC hmδ'
  have hZ : ψ.retainedMissing univ z = {m,δ} := by
    apply (eq_of_subset_of_card_le (s := ({m,δ}:Finset (Fin 7))) (t := ψ.retainedMissing univ z) ?_ ?_).symm
    · intro c h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _,hmz⟩
      · exact mem_filter.mpr ⟨mem_univ _,hδz⟩
    · rw [remote_missing_card e hzx hzs ψ,dz,card_pair hmδ'.symm]
  apply double_palette_impossible w f g hc e dx ds dz dt hzx hzs hn htx htz hts hpriv hw htw hqw htq ψ l j
  intro c hcR hcz
  have hh : c ∈ ψ.retainedMissing univ z := mem_filter.mpr ⟨mem_univ _,hcz⟩
  rw [hZ] at hh
  simp only [mem_insert,mem_singleton] at hh
  rcases hh with rfl | rfl
  · exact (mem_filter.mp hcR).2.1 hmx
  · exact hδroot.elim (mem_filter.mp hcR).2.1 (mem_filter.mp hcR).2.2

/-- The zero-step branch is entirely impossible in a positive table. -/
theorem collab_positive_N_impossible (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6) (dz : G.degree z = 5) (dt : G.degree t = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (htx : t ≠ x) (htz : t ≠ z) (hts : t ≠ s)
    (hpriv : ¬ G.Adj z t) (hw : Function.Injective w)
    (htw : ∀ i, t ≠ w i) (hqw : ∀ i, q ≠ w i) (htq : t ≠ q)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t) (j : (FanRoot G x s).Adj x q)
    (hv : ∃ c, φ.Missing z c ∧ (φ.Missing x c ∨ φ.Missing s c))
    (ha : φ.Missing s (φ.colour l)) : False := by
  classical
  let M := φ.retainedMissing univ x
  let N := φ.retainedMissing univ s
  have hMc : M.card = 3 := by
    have h := φ.degree_add_fanMissing e x
    simp only [dx,true_or,ite_true] at h
    change 5 + M.card = 8 at h
    omega
  have hNc : N.card = 2 := by
    have h := φ.degree_add_fanMissing e s
    simp only [ds,or_true,ite_true] at h
    change 6 + N.card = 8 at h
    omega
  obtain ⟨r,hr⟩ := six_missing_singleton e dt htx hts φ
  have hrt : φ.Missing t r := (mem_filter.mp (show r ∈ φ.retainedMissing univ t by rw [hr]; simp)).2
  have hrR := collab_n_stem_terminal_common w f g hc e dx ds dt hzx hzs hn htx htz hts hpriv hw htw hqw htq φ l j ha hv hrt
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < M.card by omega)
  obtain ⟨δ,hδ,hδC⟩ := hv
  have hδmem : δ ∈ M ∪ N := by
    rcases hδC with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨ψ,hs,hmz⟩ := global_route_vacancy hc e φ hzx hzs
    (A := M) (B := N) (fun a h => (mem_filter.mp h).2) (fun a h => (mem_filter.mp h).2)
    (card_pos.mp (by omega)) (card_pos.mp (by omega)) (mem_union_left _ hm) ⟨δ,hδmem,hδ⟩
  have hrout : r ∉ M ∪ N := by
    intro h
    rcases mem_union.mp h with h | h
    · exact (mem_filter.mp hrR).2.1 (mem_filter.mp h).2
    · exact (mem_filter.mp hrR).2.2 (mem_filter.mp h).2
  have hrψ : r ∈ commonPresent ψ := mem_filter.mpr ⟨mem_univ _,
    fun h => (mem_filter.mp hrR).2.1 ((hs.1 r).1 h),
    fun h => (mem_filter.mp hrR).2.2 ((hs.2.1 r).1 h)⟩
  have hrtψ := (hs.2.2.2.2.2 t r hrout).2 hrt
  have haψ : ψ.Missing s (ψ.colour l) := by rw [hs.2.2.1 _ l]; exact (hs.2.1 _).2 ha
  have hmψ := (hs.1 m).2 (mem_filter.mp hm).2
  have hrz : ¬ ψ.Missing z r := collab_positive_unused_R w f g hc e dx ds dz dt hzx hzs hn
    htx htz hts hpriv hw htw hqw htq ψ l j ⟨m,hmz,.inl hmψ⟩ hrψ hrtψ
  obtain ⟨u,hu,hur⟩ := exists_mem_notMem_of_card_lt_card
    (show ({r}:Finset (Fin 7)).card < (commonPresent ψ).card by
      have h := commonPresent_card hc e ψ
      rw [dx,ds] at h
      simp; omega)
  have huz : ψ.Missing z u := by
    by_contra h
    apply double_palette_impossible w f g hc e dx ds dz dt hzx hzs hn htx htz hts hpriv hw htw hqw htq ψ l j
    intro c hcR hcz
    have he : commonPresent ψ = {r,u} := by
      apply (eq_of_subset_of_card_le (s := ({r,u}:Finset (Fin 7))) (t := commonPresent ψ) ?_ ?_).symm
      · intro a ha'
        simp only [mem_insert,mem_singleton] at ha'
        rcases ha' with rfl | rfl
        · exact hrψ
        · exact hu
      · have h' := commonPresent_card hc e ψ
        rw [dx,ds] at h'
        rw [card_pair (show r ≠ u from fun he => hur (by simp [he]))]
        omega
    rw [he] at hcR
    simp only [mem_insert,mem_singleton] at hcR
    rcases hcR with rfl | rfl
    · exact hrz hcz
    · exact h hcz
  have hum : u ≠ m := fun h => (mem_filter.mp hu).2.1 (h.symm ▸ hmψ)
  obtain ⟨χ,hx,hy,hf,ht,_,hz⟩ := collab_private_fan_exterior_swap hc e hts htz hzx ψ l haψ hmψ hrψ hrtψ
    (.inr ⟨hrz,hmz⟩)
  have hrχ : r ∈ commonPresent χ := mem_filter.mpr ⟨mem_univ _,
    fun h => (mem_filter.mp hrψ).2.1 ((hx r).1 h),fun h => (mem_filter.mp hrψ).2.2 ((hy r).1 h)⟩
  have huχ : u ∈ commonPresent χ := mem_filter.mpr ⟨mem_univ _,
    fun h => (mem_filter.mp hu).2.1 ((hx u).1 h),fun h => (mem_filter.mp hu).2.2 ((hy u).1 h)⟩
  have hrzχ : χ.Missing z r := (hz r).2 (by rw [Equiv.swap_apply_left]; exact hmz)
  have huzχ : χ.Missing z u := (hz u).2 (by rw [Equiv.swap_apply_of_ne_of_ne (fun h => hur (by simp [h])) hum]; exact huz)
  have hp : ({r,u}:Finset (Fin 7)).card = 2 := card_pair (fun h => hur (by simp [h]))
  have hR : commonPresent χ = {r,u} := by
    apply (eq_of_subset_of_card_le (s := ({r,u}:Finset (Fin 7))) (t := commonPresent χ) ?_ ?_).symm
    · intro c h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl
      · exact hrχ
      · exact huχ
    · have h := commonPresent_card hc e χ
      rw [dx,ds] at h
      omega
  have hZ : χ.retainedMissing univ z = {r,u} := by
    apply (eq_of_subset_of_card_le (s := ({r,u}:Finset (Fin 7))) (t := χ.retainedMissing univ z) ?_ ?_).symm
    · intro c h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _,hrzχ⟩
      · exact mem_filter.mpr ⟨mem_univ _,huzχ⟩
    · rw [remote_missing_card e hzx hzs χ,dz,hp]
  have hzχ (c : Fin 7) : χ.Missing z c ↔ c ∈ commonPresent χ := by
    rw [hR,← hZ]
    simp [retainedMissing]
  exact collab_zero_fan_impossible w f g hc e dx ds hzx hzs hn hts htz hw χ l
    (by rw [hf _ l]; exact (hy _).2 haψ) hrχ ht hzχ

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.collab_positive_unused_R
#print axioms Main7A2.AuditSpecial.ProtectedRouting.collab_positive_N_impossible
