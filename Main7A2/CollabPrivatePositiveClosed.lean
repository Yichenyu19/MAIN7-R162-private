import Main7A2.CollabPrivatePositiveNClosed
import Main7A2.AuditR116OnePalette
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

theorem collab_positive_private_impossible (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6) (dz : G.degree z = 5) (dt : G.degree t = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (htx : t ≠ x) (htz : t ≠ z) (hts : t ≠ s)
    (hpriv : ¬ G.Adj z t) (hw : Function.Injective w)
    (htw : ∀ i, t ≠ w i) (hqw : ∀ i, q ≠ w i) (htq : t ≠ q)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t) (j : (FanRoot G x s).Adj x q)
    (hv : ∃ c, φ.Missing z c ∧ (φ.Missing x c ∨ φ.Missing s c)) : False := by
  classical
  have hmax : NoDouble G x s z := fun ψ h =>
    double_palette_impossible w f g hc e dx ds dz dt hzx hzs hn htx htz hts hpriv hw htw hqw htq ψ l j h
  obtain ⟨a,ha,hpre⟩ := actual_private_prefix w f g hc e dx ds hzx hzs hn hw htw hqw htq φ l j hv
  have hsingle : ∃ i, φ.colour (f i) = a ∧ φ.colour (g i) = φ.colour l := by
    rcases hpre with h | h | h
    · exact False.elim (collab_positive_N_impossible w f g hc e dx ds dz dt hzx hzs hn
        htx htz hts hpriv hw htw hqw htq φ l j hv (h.symm ▸ ha))
    · exact h
    · obtain ⟨i,k,hik,hi,hikc,hk⟩ := h
      have hiR : φ.colour (f i) ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 (hi.symm ▸ ha)
      have hbiR : φ.colour (g i) ∈ commonPresent φ := by
        by_contra hh
        exact no_exit_two w f g hc e dx ds hzx hzs hn hw φ hv i i hiR hh (.inl rfl)
      have hbkR : φ.colour (g k) ∈ commonPresent φ := by
        by_contra hh
        exact no_exit_two w f g hc e dx ds hzx hzs hn hw φ hv i k hiR hh (.inr ⟨hbiR,hikc⟩)
      exact False.elim (noDouble_two hc e dx ds hmax φ
        (φ.proper (g i) (g k) (fun he => hik (hw he))) hbiR hbkR
        (fun h => h (g i) rfl) (fun h => h (g k) rfl))
  obtain ⟨i,hi,hbi⟩ := hsingle
  let r := φ.colour l
  have hr : r ∈ commonPresent φ := by
    by_contra h
    exact no_exit_two w f g hc e dx ds hzx hzs hn hw φ hv i i
      (fun hR => (mem_filter.mp hR).2.2 (hi.symm ▸ ha))
      (fun hR => h (show r ∈ commonPresent φ by change φ.colour l ∈ commonPresent φ; rw [← hbi]; exact hR)) (.inl rfl)
  have har : a ≠ r := fun h => (mem_filter.mp hr).2.2 (h ▸ ha)
  have hrz : ¬ φ.Missing z r := fun h => h (g i) hbi
  obtain ⟨u,hu,hur⟩ := exists_mem_notMem_of_card_lt_card
    (show ({r}:Finset (Fin 7)).card < (commonPresent φ).card by
      have h := commonPresent_card hc e φ
      rw [dx,ds] at h
      simp; omega)
  have hur' : u ≠ r := fun h => hur (by simp [h])
  have huz : φ.Missing z u := by
    by_contra h
    exact noDouble_two hc e dx ds hmax φ hur'.symm hr hu hrz h
  have hR : commonPresent φ = {r,u} := by
    apply (eq_of_subset_of_card_le (s := ({r,u}:Finset (Fin 7))) (t := commonPresent φ) ?_ ?_).symm
    · intro c h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl
      · exact hr
      · exact hu
    · have h := commonPresent_card hc e φ
      rw [dx,ds] at h
      rw [card_pair hur'.symm]
      omega
  obtain ⟨b,hb⟩ := six_missing_singleton e dt htx hts φ
  have hbt : φ.Missing t b := (mem_filter.mp (show b ∈ φ.retainedMissing univ t by rw [hb]; simp)).2
  have hbR : b ∉ commonPresent φ := by
    intro h
    rw [hR] at h
    rcases mem_insert.mp h with h | h
    · exact hbt l.symm ((φ.symmetric l.symm).trans h.symm)
    · have hbu := mem_singleton.mp h
      exact collab_positive_unused_R w f g hc e dx ds dz dt hzx hzs hn
        htx htz hts hpriv hw htw hqw htq φ l j hv (hbu ▸ (show b ∈ commonPresent φ by rw [hR]; simp [hbu])) (hbu ▸ hbt) huz
  let M := φ.retainedMissing univ x
  let N := φ.retainedMissing univ s
  let C := M ∪ N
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
  have hroot (c : Fin 7) : c ∈ C ↔ φ.Missing x c ∨ φ.Missing s c := by
    simp [C,M,N,retainedMissing]
  have hcomp (c : Fin 7) : c ∉ C ↔ c ∈ commonPresent φ := by
    simp [C,M,N,retainedMissing,commonPresent]
  obtain ⟨δ,hδ,hδC⟩ := hv
  obtain ⟨ψ,hs,haz⟩ := global_route_vacancy hc e φ hzx hzs
    (A := M) (B := N) (fun a h => (mem_filter.mp h).2) (fun a h => (mem_filter.mp h).2)
    (card_pos.mp (by omega)) (card_pos.mp (by omega))
    ((hroot a).2 (.inr ha)) ⟨δ,(hroot δ).2 hδC,hδ⟩
  have hψR : commonPresent ψ = commonPresent φ := by
    ext c
    simp only [commonPresent,mem_filter,mem_univ,true_and,hs.1,hs.2.1]
  have hrψ : r ∈ commonPresent ψ := hψR.symm ▸ hr
  have huψ : u ∈ commonPresent ψ := hψR.symm ▸ hu
  have hfψ : ψ.colour (f i) = a := (hs.2.2.1 _ _).trans hi
  have hlψ : ψ.colour l = r := hs.2.2.1 _ _
  have hgψ : ψ.colour (g i) = r :=
    (hs.2.2.2.2.1 _ _ _ ((hcomp _).2 (hbi.symm ▸ hr))).trans hbi
  have huzψ := (hs.2.2.2.2.2 z u ((hcomp _).2 hu)).2 huz
  have haψ := (hs.2.1 a).2 ha
  obtain ⟨c,hc'⟩ := six_missing_singleton e dt htx hts ψ
  have hct : ψ.Missing t c := (mem_filter.mp (show c ∈ ψ.retainedMissing univ t by rw [hc']; simp)).2
  have hcC : c ∈ C := by
    by_contra hnC
    have hcφ := (hs.2.2.2.2.2 t c hnC).1 hct
    have h : c ∈ φ.retainedMissing univ t := mem_filter.mpr ⟨mem_univ _,hcφ⟩
    rw [hb] at h
    exact hbR ((mem_singleton.mp h) ▸ ((hcomp _).1 hnC))
  have hcat : c = a := by
    by_contra hne
    exact private_terminal_c w f g hc e dx ds hzx hzs hn htx htz hts hpriv hw htw hqw htq ψ l j hct
      (((hroot c).1 hcC).elim (fun h => .inl ((hs.1 c).2 h)) (fun h => .inr ((hs.2.1 c).2 h)))
      haz (.inr haψ) (Ne.symm hne)
  have hat : ψ.Missing t a := hcat ▸ hct
  have epZ := NearOrbit.endpoint_of_present_missing ψ (fun h : ψ.Missing z r => h (g i) hgψ) haz
  have epT := NearOrbit.endpoint_of_present_missing ψ (fun h : ψ.Missing t r => h l.symm ((ψ.symmetric l.symm).trans hlψ)) hat
  have epS := NearOrbit.endpoint_of_present_missing ψ (mem_filter.mp hrψ).2.2 haψ
  have p1 : (ψ.twoColour r a).Adj z (w i) := ⟨g i,.inl hgψ⟩
  have p2 : (ψ.twoColour r a).Adj x (w i) := ⟨f i,.inr hfψ⟩
  have p3 : (ψ.twoColour r a).Adj x t := ⟨l,.inl hlψ⟩
  have hzx' := p1.reachable.trans p2.reachable.symm
  have hzt := hzx'.trans p3.reachable
  have hzs' : ¬ (ψ.twoColour r a).Reachable z s := fun h =>
    ψ.three_kempe_ends_separate htz.symm hzs hts epZ epT epS hzt h
  let χ := ψ.kempeSwap r a z
  have hx := swap_present_both ψ r a z x (mem_filter.mp hrψ).2.1 (fun h => h (f i) hfψ)
  have hrχ : r ∈ commonPresent χ := mem_filter.mpr ⟨mem_univ _,hx.1,
    fun h => (mem_filter.mp hrψ).2.2 ((ψ.missing_kempeSwap_of_not_reachable r a r z s hzs').1 h)⟩
  have hua : u ≠ a := fun h => (mem_filter.mp huψ).2.2 (h.symm ▸ haψ)
  have huχ : u ∈ commonPresent χ := mem_filter.mpr ⟨mem_univ _,
    fun h => (mem_filter.mp huψ).2.1 ((fixed_missing_iff ψ r a u z x hur' hua).1 h),
    fun h => (mem_filter.mp huψ).2.2 ((fixed_missing_iff ψ r a u z s hur' hua).1 h)⟩
  have hχt : χ.Missing t r := (ψ.missing_kempeSwap r a r z t hzt).2 (by rw [Equiv.swap_apply_left]; exact hat)
  have hχz : χ.Missing z r := (ψ.missing_kempeSwap r a r z z SimpleGraph.Reachable.rfl).2
    (by rw [Equiv.swap_apply_left]; exact haz)
  have hχu : χ.Missing z u := (fixed_missing_iff ψ r a u z z hur' hua).2 huzψ
  have hχR : commonPresent χ = {r,u} := by
    apply (eq_of_subset_of_card_le (s := ({r,u}:Finset (Fin 7))) (t := commonPresent χ) ?_ ?_).symm
    · intro c h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl
      · exact hrχ
      · exact huχ
    · have h := commonPresent_card hc e χ
      rw [dx,ds] at h
      rw [card_pair hur'.symm]
      omega
  have hχZ : χ.retainedMissing univ z = {r,u} := by
    apply (eq_of_subset_of_card_le (s := ({r,u}:Finset (Fin 7))) (t := χ.retainedMissing univ z) ?_ ?_).symm
    · intro c h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _,hχz⟩
      · exact mem_filter.mpr ⟨mem_univ _,hχu⟩
    · rw [remote_missing_card e hzx hzs χ,dz,card_pair hur'.symm]
  have hχl : χ.colour l = a := by
    rw [show χ.colour l = Equiv.swap r a (ψ.colour l) from ψ.kempeSwap_colour_of_reachable r a l hzx',hlψ,Equiv.swap_apply_left]
  exact collab_zero_fan_impossible w f g hc e dx ds hzx hzs hn hts htz hw χ l
    (by rw [hχl]; exact (ψ.missing_kempeSwap_of_not_reachable r a a z s hzs').2 haψ)
    hrχ hχt (fun c => by rw [hχR,← hχZ]; simp [retainedMissing])

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.collab_positive_private_impossible
