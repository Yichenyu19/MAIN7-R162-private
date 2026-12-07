import Main7A2.AuditSpecialFullPalette

open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditReceiver
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In the presence of a second low stem, no missing colour must be
discarded from a remote low endpoint's root-link slots. -/
theorem special_remote_full_link (hc : SevenCritical G) {x y s w z r : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s ≤ 5) (hsx : s ≠ x)
    (hz : G.degree z ≤ 4) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hws : w ≠ s)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ m : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y s)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj z w)
    (hzm : φ.Missing z m) (hr : r = x ∨ r = y) (hm : φ.Missing r m) :
    (φ.twoColour m γ).Reachable z r := by
  classical
  have he := second_low_stem_gamma hc hxy hx hy hs hsx φ γ hpx hpy e
  have hf : φ.colour f ≠ γ := fun h => φ.proper f e hws (h.trans he.symm)
  have hg := AuditTight.remote_low_arm_colour hc hxy hx hy hz hxw hxz hyz φ γ hpx hpy f hf g
  by_cases hfm : φ.colour f = m
  · have hmg : m ≠ γ := hfm ▸ hf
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
    have keep (v : V) (hv : v = x ∨ v = y) (hp : ¬ φ.Missing v γ) :
        ¬ ψ.Missing v γ := by
      intro h
      by_cases hreach : (φ.twoColour m γ).Reachable z v
      · have hh := (φ.missing_kempeSwap m γ γ z v hreach).1 h
        exact hsep v hv (by simpa only [Equiv.swap_apply_right] using hh) hreach
      · exact hp ((φ.missing_kempeSwap_of_not_reachable m γ γ z v hreach).1 h)
    have hx' := keep x (.inl rfl) hpx
    have hy' := keep y (.inr rfl) hpy
    have hreach : (φ.twoColour m γ).Reachable z y := by
      have a : (φ.twoColour m γ).Adj z w := ⟨g,.inr hg⟩
      have b : (φ.twoColour m γ).Adj y w := ⟨f,.inl hfm⟩
      exact a.reachable.trans b.symm.reachable
    have he' : ψ.colour e = m := by
      rw [φ.kempeSwap_colour_of_reachable m γ e hreach,he,Equiv.swap_apply_right]
    exact hmg (he'.symm.trans (second_low_stem_gamma hc hxy hx hy hs hsx ψ γ hx' hy' e))
  · exact AuditTight.remote_low_arm_link hc hxy hx hy hz hxw hxz hyz
      φ γ m hpx hpy f hf hfm g hzm hr hm

private theorem endpoint {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    {v : V} {m γ : Fin 7} (hm : φ.Missing v m) (hg : ¬ φ.Missing v γ) :
    ∃! w, (φ.twoColour m γ).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hg
  refine ⟨w,⟨e,.inr he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · exact (hm f hf).elim
  · by_contra hne
    exact φ.proper f e hne (hf.trans he.symm)

/-- All missing sets of two actual remote arms at distinct supports
are disjoint when the second low stem is present. -/
theorem special_two_remote_disjoint (hc : SevenCritical G) {x y s w z u t : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s ≤ 5) (hsx : s ≠ x)
    (hz : G.degree z ≤ 4) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (ht : G.degree t ≤ 4) (hxu : x ≠ u) (hxt : x ≠ t) (hyt : y ≠ t)
    (hws : w ≠ s) (hus : u ≠ s) (hwu : w ≠ u)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y s)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj z w)
    (a : (FanRoot G x y).Adj y u) (b : (FanRoot G x y).Adj t u) :
    Disjoint (φ.retainedMissing univ z) (φ.retainedMissing univ t) := by
  classical
  have he := second_low_stem_gamma hc hxy hx hy hs hsx φ γ hpx hpy e
  have hf : φ.colour f ≠ γ := fun h => φ.proper f e hws (h.trans he.symm)
  have ha : φ.colour a ≠ γ := fun h => φ.proper a e hus (h.trans he.symm)
  have hg := AuditTight.remote_low_arm_colour hc hxy hx hy hz hxw hxz hyz φ γ hpx hpy f hf g
  have hb := AuditTight.remote_low_arm_colour hc hxy hx hy ht hxu hxt hyt φ γ hpx hpy a ha b
  have hzt : z ≠ t := by
    intro h
    subst t
    exact φ.proper g b hwu (hg.trans hb.symm)
  apply Finset.disjoint_left.mpr
  intro m hmz hmt
  have hzm : φ.Missing z m := (mem_filter.mp hmz).2
  have htm : φ.Missing t m := (mem_filter.mp hmt).2
  have hmg : m ≠ γ := fun h => hzm g (hg.trans h.symm)
  obtain ⟨r,hr,hmr,hgr,hrz,hrt⟩ :
      ∃ r : V, (r = x ∨ r = y) ∧ φ.Missing r m ∧ ¬ φ.Missing r γ ∧ r ≠ z ∧ r ≠ t := by
    rcases root_coverage hc hxy hx hy φ γ hpx hpy m hmg with h | h
    · exact ⟨x,.inl rfl,h,hpx,hxz,hxt⟩
    · exact ⟨y,.inr rfl,h,hpy,hyz,hyt⟩
  have lz := special_remote_full_link hc hxy hx hy hs hsx hz hxw hxz hyz hws
    φ γ m hpx hpy e f g hzm hr hmr
  have lt := special_remote_full_link hc hxy hx hy hs hsx ht hxu hxt hyt hus
    φ γ m hpx hpy e a b htm hr hmr
  exact φ.three_kempe_ends_separate hrz hrt hzt
    (endpoint φ hmr hgr) (endpoint φ hzm (fun h => h g hg))
    (endpoint φ htm (fun h => h b hb)) lz.symm lt.symm

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.special_remote_full_link
#print axioms Main7A2.AuditSpecial.special_two_remote_disjoint
