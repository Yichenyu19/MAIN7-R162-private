import Main7A2.AuditSpecialPureGateway

open Finset Main7 Main7.ProperEdgeColouring
open Main7A2.AuditReceiver
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

namespace Main7A2.AuditSpecial

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A second low neighbour of a cubic-full root must be on the
unique common-present colour, by the real tight projection. -/
theorem second_low_stem_gamma (hc : SevenCritical G) {x y s : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s ≤ 5) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y s) : φ.colour e = γ := by
  classical
  by_contra hn
  let J := φ.colourMatching γ (G.deleteEdges_le _)
  let H := G.deleteEdges J.edgeSet
  have he : H.Adj y s := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(SimpleGraph.deleteEdges_adj.mp e).1,?_⟩
    intro hm
    obtain ⟨f,hf⟩ := SimpleGraph.Subgraph.mem_edgeSet.mp hm
    exact hn hf
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sx,sy,fx,fy⟩ :=
    AuditTight.cubic_full_shave hc hxy hx hy φ γ hpx hpy
  have hf := fy s he hsx
  have hsub : F ≤ G := hFH.trans (G.deleteEdges_le _)
  have hdeg : F.degree s ≤ G.degree s := SimpleGraph.degree_le_of_le hsub
  omega

/-- An actual low second stem occupies all its missing colours as
root link slots, not just those different from its stem. -/
theorem second_low_stem_link (hc : SevenCritical G) {x y s r : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s ≤ 5) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ m : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y s)
    (hsm : φ.Missing s m) (hr : r = x ∨ r = y) (hm : φ.Missing r m) :
    (φ.twoColour m γ).Reachable s r := by
  classical
  have he := second_low_stem_gamma hc hxy hx hy hs hsx φ γ hpx hpy e
  have hmg : m ≠ γ := by
    intro h
    subst m
    exact hsm e.symm ((φ.symmetric e).symm.trans he)
  by_contra hnot
  have hsep (v : V) (hv : v = x ∨ v = y) (hmv : φ.Missing v m) :
      ¬ (φ.twoColour m γ).Reachable s v := by
    have heq : v = r := by
      rcases hv with hv | hv <;> rcases hr with hr | hr
      · exact hv.trans hr.symm
      · subst v; subst r
        exact False.elim (hc.no_seven_colour ⟨φ.restoreEdge m hmv hm⟩)
      · subst v; subst r
        exact False.elim (hc.no_seven_colour ⟨φ.restoreEdge m hm hmv⟩)
      · exact hv.trans hr.symm
    simpa only [heq] using hnot
  let ψ := φ.kempeSwap m γ s
  have keep (v : V) (hv : v = x ∨ v = y) (hp : ¬ φ.Missing v γ) :
      ¬ ψ.Missing v γ := by
    intro h
    by_cases hreach : (φ.twoColour m γ).Reachable s v
    · have hh := (φ.missing_kempeSwap m γ γ s v hreach).1 h
      exact hsep v hv (by simpa only [Equiv.swap_apply_right] using hh) hreach
    · exact hp ((φ.missing_kempeSwap_of_not_reachable m γ γ s v hreach).1 h)
  have hx' := keep x (.inl rfl) hpx
  have hy' := keep y (.inr rfl) hpy
  have hreach : (φ.twoColour m γ).Reachable s y :=
    (show (φ.twoColour m γ).Adj s y from ⟨e.symm,.inr ((φ.symmetric e).symm.trans he)⟩).reachable
  have he' : ψ.colour e = m := by
    rw [φ.kempeSwap_colour_of_reachable m γ e hreach,he,Equiv.swap_apply_right]
  exact hmg (he'.symm.trans (second_low_stem_gamma hc hxy hx hy hs hsx ψ γ hx' hy' e))

private theorem endpoint {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    {v : V} {m γ : Fin 7} (hm : φ.Missing v m) (hg : ¬ φ.Missing v γ) :
    ∃! w, (φ.twoColour m γ).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hg
  refine ⟨w,⟨e,.inr he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · exact (hm f hf).elim
  · by_contra hne
    exact φ.proper f e hne (hf.trans he.symm)

/-- A second cubic neighbour leaves only two link slots, excluding
any further actual remote cubic arm at another support. -/
theorem double_cubic_excludes_remote_arm (hc : SevenCritical G) {x y s : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s = 3) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y s)
    (a : Arm G x y) (has : a.w ≠ s) : False := by
  classical
  have he := second_low_stem_gamma hc hxy hx hy (by omega) hsx φ γ hpx hpy e
  have ha : φ.colour a.stem ≠ γ := fun h => φ.proper a.stem e has (h.trans he.symm)
  have hla := a.colour_leg hc hxy hx hy φ γ hpx hpy ha
  have hsy : s ≠ y := e.ne.symm
  have hsg : ¬ φ.Missing s γ := fun h => h e.symm ((φ.symmetric e).symm.trans he)
  have hzs : a.z ≠ s := by
    intro h
    have f : (FanRoot G x y).Adj s a.w := h ▸ a.leg
    have hf : φ.colour f = γ := by simpa [f,h] using hla
    exact φ.proper f e.symm a.stem.ne.symm
      (hf.trans ((φ.symmetric e).symm.trans he).symm)
  let A := a.slots φ
  let B := φ.retainedMissing univ s
  let U := (univ : Finset (Fin 7)).erase γ
  have hA := a.slot_card φ hxy
  have hB : B.card = 4 := by
    have h := φ.degree_add_fanMissing hxy s
    simp only [hs,hsx,hsy,or_self,ite_false,Nat.add_zero] at h
    change 3 + B.card = 7 at h
    omega
  have hAU : A ⊆ U := a.slots_subset φ γ hla
  have hBU : B ⊆ U := by
    intro m hm
    have hmm : φ.Missing s m := (mem_filter.mp hm).2
    apply mem_erase.mpr
    exact ⟨fun h => hsg (h ▸ hmm),mem_univ _⟩
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro m hm hn
    obtain ⟨hmc,hzm⟩ := (a.slot_mem φ m).1 hm
    have hsm : φ.Missing s m := (mem_filter.mp hn).2
    have hmg := (mem_erase.mp (hAU hm)).1
    obtain ⟨r,hr,hmr,hgr,hrz,hrs⟩ :
        ∃ r : V, (r = x ∨ r = y) ∧ φ.Missing r m ∧ ¬ φ.Missing r γ ∧
          r ≠ a.z ∧ r ≠ s := by
      rcases root_coverage hc hxy hx hy φ γ hpx hpy m hmg with h | h
      · exact ⟨x,.inl rfl,h,hpx,a.hxz,hsx.symm⟩
      · exact ⟨y,.inr rfl,h,hpy,a.hyz,hsy.symm⟩
    have la := AuditTight.remote_low_arm_link hc hxy hx hy (by rw [a.hz]; decide)
      a.hxw a.hxz a.hyz φ γ m hpx hpy a.stem ha hmc.symm a.leg hzm hr hmr
    have ls := second_low_stem_link hc hxy hx hy (by omega) hsx φ γ m hpx hpy e hsm hr hmr
    exact φ.three_kempe_ends_separate hrz hrs hzs
      (endpoint φ hmr hgr) (endpoint φ hzm (fun h => h a.leg hla))
      (endpoint φ hsm hsg) la.symm ls.symm
  have hcard := card_le_card (Finset.union_subset hAU hBU)
  have hU : U.card = 6 := by simp [U]
  rw [card_union_of_disjoint hd,hU,hB] at hcard
  change 3 ≤ A.card at hA
  omega

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.second_low_stem_gamma
#print axioms Main7A2.AuditSpecial.second_low_stem_link
#print axioms Main7A2.AuditSpecial.double_cubic_excludes_remote_arm
