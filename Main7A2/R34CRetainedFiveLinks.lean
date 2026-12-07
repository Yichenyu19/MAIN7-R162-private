import Main7A2.AuditFiveFiveSixExclusion
import Main7A2.NearOrbitPhysicalSlots
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem swap_gamma_present {P : SimpleGraph V}
    (φ : ProperEdgeColouring P 7) (m γ : Fin 7) (s v : V)
    (hγ : ¬ φ.Missing v γ)
    (hsep : φ.Missing v m → ¬ (φ.twoColour m γ).Reachable s v) :
    ¬ (φ.kempeSwap m γ s).Missing v γ := by
  intro hm
  by_cases h : (φ.twoColour m γ).Reachable s v
  · have h' := (φ.missing_kempeSwap m γ γ s v h).1 hm
    exact hsep (by simpa only [Equiv.swap_apply_right] using h') h
  · exact hγ ((φ.missing_kempeSwap_of_not_reachable m γ γ s v h).1 hm)


theorem five_five_retained_arm_link (hc : SevenCritical G)
    {x y w z r : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ m : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ≠ γ)
    (hfm : φ.colour f ≠ m)
    (g : (FanRoot G x y).Adj w z)
    (hzm : φ.Missing z m) (hr : r = x ∨ r = y) (hm : φ.Missing r m) :
    (φ.twoColour m γ).Reachable z r := by
  classical
  have hleg := five_five_low_arm hc e hx hy hxw hxz hyz hz φ γ hpx hpy f g hf
  have hmg : m ≠ γ := fun h => hzm g.symm ((φ.symmetric g).symm.trans (hleg.trans h.symm))
  by_contra hnot
  have hsep (v : V) (hv : v = x ∨ v = y) (hmv : φ.Missing v m) :
      ¬ (φ.twoColour m γ).Reachable z v := by
    have heq : v = r := by
      rcases hv with hv | hv <;> rcases hr with hr | hr
      · exact hv.trans hr.symm
      · subst v; subst r
        exact False.elim (hc.no_seven_colour ⟨φ.restoreEdge m hmv hm⟩)
      · subst v; subst r
        exact False.elim (hc.no_seven_colour ⟨φ.restoreEdge m hm hmv⟩)
      · exact hv.trans hr.symm
    simpa only [heq] using hnot
  let ψ := φ.kempeSwap m γ z
  have hx' := swap_gamma_present φ m γ z x hpx (hsep x (.inl rfl))
  have hy' := swap_gamma_present φ m γ z y hpy (hsep y (.inr rfl))
  have hf' : ψ.colour f = φ.colour f := by
    by_cases h : (φ.twoColour m γ).Reachable z y
    · rw [φ.kempeSwap_colour_of_reachable m γ f h]
      exact Equiv.swap_apply_of_ne_of_ne hfm hf
    · exact φ.kempeSwap_colour_of_not_reachable m γ f h
  have hleg' := five_five_low_arm hc e hx hy hxw hxz hyz hz ψ γ hx' hy' f g (hf'.trans_ne hf)
  have hzreach : (φ.twoColour m γ).Reachable z w :=
    (show (φ.twoColour m γ).Adj z w from ⟨g.symm,.inr ((φ.symmetric g).symm.trans hleg)⟩).reachable
  have hc' : ψ.colour g = m := by
    rw [φ.kempeSwap_colour_of_reachable m γ g hzreach,hleg,Equiv.swap_apply_right]
  exact hmg (hc'.symm.trans hleg')


/-- A retained C stem can never coexist with a retained six stem
at a genuine five-five root. -/
theorem five_five_six_retained_no_C (hc : SevenCritical G)
    {x y w s : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hs : G.degree s = 6) (hwC : w ∈ clmzC G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ≠ γ)
    (l : (FanRoot G x y).Adj y s) (hl : φ.colour l ≠ γ) : False := by
  classical
  obtain ⟨hw7,z,t,hzt,ewz,hz,ewt,ht⟩ := (mem_clmzC G w).1 hwC
  have hxw : x ≠ w := by intro h; rw [h,hw7] at hx; omega
  have hxz : x ≠ z := by intro h; rw [h,hz] at hx; omega
  have hyz : y ≠ z := by intro h; rw [h,hz] at hy; omega
  have hsz : s ≠ z := by intro h; rw [h,hz] at hs; omega
  have hsx : s ≠ x := by intro h; rw [h,hx] at hs; omega
  have hsy : s ≠ y := l.ne.symm
  have g := fanRoot_adj_of_ne ewz hxw.symm f.ne.symm
  have hg := five_five_low_arm hc e hx hy hxw hxz hyz (by omega) φ γ hpx hpy f g hf
  have hsg := five_five_six_missing hc e hx hy hs φ γ hpx hpy l hl
  have hzM := φ.degree_add_fanMissing e z
  simp only [hz,hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hzM
  obtain ⟨m,hm,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({φ.colour f,φ.colour l} : Finset (Fin 7)).card < (φ.retainedMissing univ z).card by
      have h := card_insert_le (φ.colour f) ({φ.colour l} : Finset (Fin 7))
      simp at h
      omega)
  have hzm := (mem_filter.mp hm).2
  have hfm : φ.colour f ≠ m := fun h => hn (by simp [h])
  have hlm : φ.colour l ≠ m := fun h => hn (by simp [h])
  have hmg : m ≠ γ := fun h => hzm g.symm ((φ.symmetric g).symm.trans (hg.trans h.symm))
  have hsm : ¬ φ.Missing s m := by
    intro h
    have hcount := φ.degree_add_fanMissing e s
    simp only [hs,hsx,hsy,or_self,ite_false,Nat.add_zero] at hcount
    have hcard : (φ.retainedMissing univ s).card = 1 := by omega
    have hsub : ({m,γ} : Finset (Fin 7)) ⊆ φ.retainedMissing univ s := by
      intro c hc'
      simp only [mem_insert,mem_singleton] at hc'
      rcases hc' with rfl | rfl
      · simp [retainedMissing,h]
      · simp [retainedMissing,hsg]
    have hh := card_le_card hsub
    simp [hmg,hcard] at hh
  obtain ⟨r,hr,hmr,hgr,hrz,hrs⟩ :
      ∃ r : V, (r = x ∨ r = y) ∧ φ.Missing r m ∧ ¬ φ.Missing r γ ∧ r ≠ z ∧ r ≠ s := by
    rcases five_five_root_coverage hc e hx hy φ γ hpx hpy m hmg with h | h
    · exact ⟨x,.inl rfl,h,hpx,hxz,hsx.symm⟩
    · exact ⟨y,.inr rfl,h,hpy,hyz,hsy.symm⟩
  have hL := five_five_six_link hc e hx hy hs φ γ m hpx hpy l hl hlm hr hmr
  have hZ := five_five_retained_arm_link hc e hx hy hxw hxz hyz (by omega)
    φ γ m hpx hpy f hf hfm g hzm hr hmr
  exact φ.three_kempe_ends_separate hrs hrz hsz
    (NearOrbit.endpoint_of_missing_present φ hmr hgr)
    (NearOrbit.endpoint_of_present_missing φ hsm hsg)
    (NearOrbit.endpoint_of_missing_present φ hzm (fun h => h g.symm ((φ.symmetric g).symm.trans hg)))
    hL.symm hZ.symm

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_five_retained_arm_link
#print axioms Main7A2.AuditSpecial.five_five_six_retained_no_C
