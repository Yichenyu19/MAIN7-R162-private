import Main7A2.AuditR114DoubleSwapEndpoints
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

/-- Both possible root/terminal endpoint cases have been closed.
The remaining actual exchange preserves the root missing palettes
and leaves the same common colour missing at z and t. -/
theorem double_detached_swap_prefix (hc : SevenCritical G) (e : G.Adj x s)
    (dz : G.degree z = 5) (dt : G.degree t = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (htx : t ≠ x) (htz : t ≠ z) (hts : t ≠ s)
    (hpriv : ¬ G.Adj z t) (hw : Function.Injective w)
    (htw : ∀ i, t ≠ w i)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t)
    {a m r : Fin 7} (ha : φ.Missing s a) (haz : φ.Missing z a)
    (hm : φ.Missing x m) (hmz : φ.Missing z m)
    (hr : r ∈ commonPresent φ) (hrt : φ.Missing t r)
    (hp : PrivatePrefix w f g φ l a)
    (hheads : ∀ i, ¬ φ.Missing s (φ.colour (g i))) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x s) 7,
      (∀ c, ψ.Missing x c ↔ φ.Missing x c) ∧
      (∀ c, ψ.Missing s c ↔ φ.Missing s c) ∧
      ψ.Missing z a ∧ ψ.Missing z r ∧ ψ.Missing t r ∧
      r ∈ commonPresent ψ ∧ PrivatePrefix w f g ψ l a ∧
      (∀ i, ¬ ψ.Missing s (ψ.colour (g i))) := by
  classical
  have har : a ≠ r := fun he => (mem_filter.mp hr).2.2 (he ▸ ha)
  have ham : a ≠ m := fun he => hc.no_seven_colour ⟨φ.restoreEdge a (he.symm ▸ hm) ha⟩
  have hmr : m ≠ r := fun he => (mem_filter.mp hr).2.1 (he ▸ hm)
  have hsm : ¬ φ.Missing s m := fun h => hc.no_seven_colour ⟨φ.restoreEdge m hm h⟩
  have hsr := (mem_filter.mp hr).2.2
  have hxr := (mem_filter.mp hr).2.1
  have hzcol : φ.retainedMissing univ z = {a,m} := by
    apply (eq_of_subset_of_card_le (s := ({a,m}:Finset (Fin 7))) (t := φ.retainedMissing univ z) ?_ ?_).symm
    · intro c h
      simp only [mem_insert,mem_singleton] at h
      rcases h with he | he
      · subst c; exact mem_filter.mpr ⟨mem_univ _,haz⟩
      · subst c; exact mem_filter.mpr ⟨mem_univ _,hmz⟩
    · rw [remote_missing_card e hzx hzs φ,dz,card_pair ham]
  have hzr : ¬ φ.Missing z r := by
    intro h
    have hh : r ∈ φ.retainedMissing univ z := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [hzcol] at hh
    simp [har.symm,hmr.symm] at hh
  obtain ⟨b,hb⟩ := six_missing_singleton e dt htx hts φ
  have hrb : r = b := by
    have hh : r ∈ φ.retainedMissing univ t := mem_filter.mpr ⟨mem_univ _,hrt⟩
    rw [hb] at hh
    exact mem_singleton.mp hh
  have htm : ¬ φ.Missing t m := by
    intro h
    have hh : m ∈ φ.retainedMissing univ t := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [hb] at hh
    exact hmr ((mem_singleton.mp hh).trans hrb.symm)
  have comm : φ.twoColour r m = φ.twoColour m r := by
    ext u v
    constructor <;> rintro ⟨f,hf⟩ <;> exact ⟨f,hf.symm⟩
  have epX : ∃! v, (φ.twoColour r m).Adj x v := by
    rw [comm]
    exact NearOrbit.endpoint_of_missing_present φ hm hxr
  have epZ : ∃! v, (φ.twoColour r m).Adj z v := by
    rw [comm]
    exact NearOrbit.endpoint_of_missing_present φ hmz hzr
  have epT := NearOrbit.endpoint_of_missing_present φ hrt htm
  have hnx : ¬ (φ.twoColour r m).Reachable z x := by
    intro hx
    have ht := φ.three_kempe_ends_separate hzx htz.symm htx.symm epZ epX epT hx
    exact double_swap_reaches_x w f g hc e hzx hzs hn htx htz hts hpriv hw htw φ l ha haz hm hr hrt hp hx ht
  have hnt : ¬ (φ.twoColour r m).Reachable z t := by
    intro ht
    exact double_swap_reaches_t w f g hc e hzx hzs hn htx htz hts hpriv hw htw φ l ha haz hm hmz hr hrt hp hnx ht
  let ψ := φ.kempeSwap r m z
  have hs (c : Fin 7) : ψ.Missing s c ↔ φ.Missing s c := by
    by_cases hre : (φ.twoColour r m).Reachable z s
    · rw [show ψ.Missing s c ↔ φ.Missing s (Equiv.swap r m c) from φ.missing_kempeSwap r m c z s hre]
      by_cases hc' : c = r
      · subst c; simp only [Equiv.swap_apply_left]; exact iff_of_false hsm hsr
      by_cases hc'' : c = m
      · subst c; simp only [Equiv.swap_apply_right]; exact iff_of_false hsr hsm
      rw [Equiv.swap_apply_of_ne_of_ne hc' hc'']
    · exact φ.missing_kempeSwap_of_not_reachable r m c z s hre
  have hx (c : Fin 7) : ψ.Missing x c ↔ φ.Missing x c :=
    φ.missing_kempeSwap_of_not_reachable r m c z x hnx
  have hza : ψ.Missing z a :=
    (φ.missing_kempeSwap r m a z z SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_of_ne_of_ne har ham]; exact haz)
  have hzr' : ψ.Missing z r :=
    (φ.missing_kempeSwap r m r z z SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hmz)
  refine ⟨ψ,hx,hs,hza,hzr',(φ.missing_kempeSwap_of_not_reachable r m r z t hnt).2 hrt,
    mem_filter.mpr ⟨mem_univ _,fun h => hxr ((hx r).1 h),fun h => hsr ((hs r).1 h)⟩,?_,?_⟩
  · have hF (i : Fin 2) : ψ.colour (f i) = φ.colour (f i) := φ.kempeSwap_colour_of_not_reachable r m (f i) hnx
    have hL : ψ.colour l = φ.colour l := φ.kempeSwap_colour_of_not_reachable r m l hnx
    have fix (i : Fin 2) (hi : φ.colour (g i) ≠ r) : ψ.colour (g i) = φ.colour (g i) := by
      rw [show ψ.colour (g i) = _ from φ.kempeSwap_colour_of_reachable r m (g i) SimpleGraph.Reachable.rfl,Equiv.swap_apply_of_ne_of_ne hi (fun he => hmz (g i) he)]
    have ex (i : Fin 2) (hi : φ.colour (g i) = r) : ψ.Missing x (ψ.colour (g i)) := by
      rw [show ψ.colour (g i) = _ from φ.kempeSwap_colour_of_reachable r m (g i) SimpleGraph.Reachable.rfl,hi,Equiv.swap_apply_left]
      exact (hx m).2 hm
    have hsa := (hs a).2 ha
    rcases hp with h | h | h
    · exact .inl (hL.trans h)
    · obtain ⟨i,hi,hj⟩ := h
      have hia := (hF i).trans hi
      by_cases hir : φ.colour (g i) = r
      · exact False.elim (ready_n_impossible w f g hc e hzx hzs hn hw ψ (.inl ⟨i,hia.symm ▸ hsa,hia.symm ▸ hza,ex i hir⟩))
      · exact .inr (.inl ⟨i,hia,(fix i hir).trans (hj.trans hL.symm)⟩)
    · obtain ⟨i,j,hij,hi,hijc,hj⟩ := h
      have hia := (hF i).trans hi
      by_cases hir : φ.colour (g i) = r
      · exact False.elim (ready_n_impossible w f g hc e hzx hzs hn hw ψ (.inl ⟨i,hia.symm ▸ hsa,hia.symm ▸ hza,ex i hir⟩))
      · have hlink := (fix i hir).trans (hijc.trans (hF j).symm)
        by_cases hjr : φ.colour (g j) = r
        · exact False.elim (ready_n_impossible w f g hc e hzx hzs hn hw ψ (.inr (.inl ⟨i,j,hij,hia.symm ▸ hsa,hia.symm ▸ hza,hlink,ex j hjr⟩)))
        · exact .inr (.inr ⟨i,j,hij,hia,hlink,(fix j hjr).trans (hj.trans hL.symm)⟩)
  ·
    intro i h
    have hcol := φ.kempeSwap_colour_of_reachable r m (g i) SimpleGraph.Reachable.rfl
    have hi := (hs _).1 h
    rw [hcol] at hi
    by_cases hir : φ.colour (g i) = r
    · rw [hir,Equiv.swap_apply_left] at hi
      exact hsm hi
    by_cases him : φ.colour (g i) = m
    · rw [him,Equiv.swap_apply_right] at hi
      exact hsr hi
    rw [Equiv.swap_apply_of_ne_of_ne hir him] at hi
    exact hheads i hi

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.double_detached_swap_prefix
