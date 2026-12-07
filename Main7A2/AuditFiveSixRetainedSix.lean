import Main7A2.AuditFiveSixSingleDichotomy

open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every missing colour of a retained six-stem is one of the two
common colours: otherwise it could not be full in the double kernel. -/
theorem five_six_retained_six_missing (hc : SevenCritical G)
    {x y s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hs : G.degree s = 6) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y s)
    (hf : φ.colour f ∉ commonPresent φ)
    {m : Fin 7} (hm : φ.Missing s m) : m ∈ commonPresent φ := by
  classical
  let K := univ \ commonPresent φ
  let H := φ.rootedRetention K
  have hc' := commonPresent_card hc e φ
  have hk : K.card = 5 := by
    dsimp [K]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have hfs : H.Adj y s := .inl ⟨f,mem_sdiff.mpr ⟨mem_univ _,hf⟩⟩
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sy,fy⟩ := five_six_double_kernel hc e hx hy φ
  have hsF := fy s hfs hsx
  have hle : F.degree s ≤ H.degree s := SimpleGraph.degree_le_of_le hFH
  have hcount := φ.degree_rootedRetention_add_missing K e s
  have hsy : s ≠ y := f.ne.symm
  simp only [hsx,hsy,or_self,ite_false,Nat.add_zero] at hcount
  change H.degree s + (φ.retainedMissing K s).card = K.card at hcount
  by_contra hn
  have hmem : m ∈ φ.retainedMissing K s :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,hm⟩
  have hp := card_pos.mpr (show (φ.retainedMissing K s).Nonempty from ⟨m,hmem⟩)
  omega

/-- The missing set of a nonroot six vertex is a singleton. -/
theorem six_missing_singleton
    {x y s : V} (e : G.Adj x y) (hs : G.degree s = 6)
    (hsx : s ≠ x) (hsy : s ≠ y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    ∃ γ : Fin 7, φ.retainedMissing univ s = {γ} := by
  classical
  have h := φ.degree_add_fanMissing e s
  simp only [hs,hsx,hsy,or_self,ite_false,Nat.add_zero] at h
  exact card_eq_one.mp (by omega : (φ.retainedMissing univ s).card = 1)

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



/-- A retained six-stem missing a common colour is locked to the
unique root missing any non-stem outside colour. -/
theorem five_six_retained_six_link (hc : SevenCritical G)
    {x y s r : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hs : G.degree s = 6) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y s)
    (hf : φ.colour f ∉ commonPresent φ)
    (γ m : Fin 7) (hγ : φ.Missing s γ)
    (hmout : m ∉ commonPresent φ) (hfm : φ.colour f ≠ m)
    (hr : r = x ∨ r = y) (hm : φ.Missing r m) :
    (φ.twoColour m γ).Reachable s r := by
  classical
  have hγR := five_six_retained_six_missing hc e hx hy hs hsx φ f hf hγ
  obtain ⟨_,hpx,hpy⟩ := mem_filter.mp hγR
  have hmg : m ≠ γ := fun he => hmout (he ▸ hγR)
  have hfγ : φ.colour f ≠ γ := fun he => hf (he.symm ▸ hγR)
  have hsm : ¬ φ.Missing s m := fun h => hmout
    (five_six_retained_six_missing hc e hx hy hs hsx φ f hf h)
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
  have hx' := swap_gamma_present φ m γ s x hpx (hsep x (.inl rfl))
  have hy' := swap_gamma_present φ m γ s y hpy (hsep y (.inr rfl))
  have hsub : commonPresent φ ⊆ commonPresent ψ := by
    intro c h
    obtain ⟨_,hcx,hcy⟩ := mem_filter.mp h
    by_cases he : c = γ
    · subst c
      exact mem_filter.mpr ⟨mem_univ _,hx',hy'⟩
    have hcm : c ≠ m := fun he => hmout (he ▸ h)
    have hp (v : V) (hv : ¬ φ.Missing v c) : ¬ ψ.Missing v c := by
      intro hn
      by_cases hh : (φ.twoColour m γ).Reachable s v
      · have hh' := (φ.missing_kempeSwap m γ c s v hh).1 hn
        rw [Equiv.swap_apply_of_ne_of_ne hcm he] at hh'
        exact hv hh'
      · exact hv ((φ.missing_kempeSwap_of_not_reachable m γ c s v hh).1 hn)
    exact mem_filter.mpr ⟨mem_univ _,hp x hcx,hp y hcy⟩
  have hc1 := commonPresent_card hc e φ
  have hc2 := commonPresent_card hc e ψ
  have hR : commonPresent ψ = commonPresent φ :=
    (eq_of_subset_of_card_le hsub (by omega)).symm
  have hcol : ψ.colour f = φ.colour f := by
    by_cases h : (φ.twoColour m γ).Reachable s y
    · rw [φ.kempeSwap_colour_of_reachable m γ f h,Equiv.swap_apply_of_ne_of_ne hfm hfγ]
    · exact φ.kempeSwap_colour_of_not_reachable m γ f h
  have hfm' : ψ.colour f ∉ commonPresent ψ := by rw [hR,hcol]; exact hf
  have hm' : ψ.Missing s m :=
    (φ.missing_kempeSwap m γ m s s SimpleGraph.Reachable.rfl).2 (by
      rw [Equiv.swap_apply_left]; exact hγ)
  have hnew := five_six_retained_six_missing hc e hx hy hs hsx ψ f hfm' hm'
  rw [hR] at hnew
  exact hmout hnew

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_retained_six_missing
#print axioms Main7A2.AuditSpecial.six_missing_singleton
#print axioms Main7A2.AuditSpecial.five_six_retained_six_link
