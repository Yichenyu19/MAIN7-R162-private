import Main7A2.R36COwnerLink
import Main7A2.R36CFourCleanSaturation

open Main7 Main7.ProperEdgeColouring Finset Main7A2.AuditReceiver Main7A2.AuditSpecial
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem root_link (hc : SevenCritical G) {x y : V}
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (a b : Fin 7)
    (hxa : φ.Missing x a) (hyb : φ.Missing y b) :
    (φ.twoColour a b).Reachable x y := by
  by_contra hn
  let ψ := φ.kempeSwap a b y
  exact hc.no_seven_colour ⟨ψ.restoreEdge a
    ((φ.missing_kempeSwap_of_not_reachable a b a y x (fun h => hn h.symm)).2 hxa)
    ((φ.missing_kempeSwap a b a y y SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hyb))⟩

private theorem full_root_missing_unique {x y : V} (hxy : G.Adj x y) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {a b : Fin 7}
    (ha : φ.Missing y a) (hb : φ.Missing y b) : a = b := by
  have h := φ.degree_add_fanMissing hxy y
  simp only [hy,or_true,ite_true] at h
  exact card_le_one.mp (by omega : (φ.retainedMissing univ y).card ≤ 1)
    a (by simp [retainedMissing,ha]) b (by simp [retainedMissing,hb])

private theorem owner_normalized (hc : SevenCritical G) {x y u s : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s ≤ 5) (hsx : s ≠ x)
    (e : (FanRoot G x y).Adj x u) (f : (FanRoot G x y).Adj y s) :
    ∃ φ : ProperEdgeColouring (FanRoot G x y) 7, ∃ γ β : Fin 7,
      ¬ φ.Missing x γ ∧ ¬ φ.Missing y γ ∧ φ.Missing y β ∧
      φ.Missing s β ∧ φ.colour e = β := by
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour hxy
  obtain ⟨γ,hpx,hpy⟩ := exists_shared_colour hc hxy hx hy φ
  have hcard := φ.degree_add_fanMissing hxy y
  simp only [hy,or_true,ite_true] at hcard
  obtain ⟨β,hb⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  obtain ⟨ψ,hx',hy',hyβ,hsβ⟩ := special_normalize_beta hc hxy hx hy hs hsx
    φ γ β hpx hpy (mem_filter.mp hb).2 f
  by_cases he : ψ.colour e = γ
  · obtain ⟨ρ,hx'',hy'',hyγ,hsγ,_,hcol,_⟩ :=
      special_swap_common hc hxy hx hy hs hsx ψ γ β hx' hy' hyβ hsβ f
    exact ⟨ρ,β,γ,hx'',hy'',hyγ,hsγ,(hcol x u hxy.ne hsx.symm e).trans he⟩
  · have hm := (root_coverage hc hxy hx hy ψ γ hx' hy' (ψ.colour e) he).resolve_left
      (fun h => h e rfl)
    exact ⟨ψ,γ,β,hx',hy',hyβ,hsβ,full_root_missing_unique hxy hy ψ hm hyβ⟩

theorem r36c_no_two_C5_centres (hc : SevenCritical G) {x y u s t : V}
    (hx : G.degree x = 3) (hy : G.degree y = 7) (hu : G.degree u = 7)
    (hs : G.degree s = 5) (ht : G.degree t = 5)
    (hxy : G.Adj x y) (hxu : G.Adj x u) (hys : G.Adj y s) (hut : G.Adj u t)
    (hyu : y ≠ u) : False := by
  classical
  have hsx : s ≠ x := by intro h; rw [h,hx] at hs; omega
  have htx : t ≠ x := by intro h; rw [h,hx] at ht; omega
  have hty : t ≠ y := by intro h; rw [h,hy] at ht; omega
  let e : (FanRoot G x y).Adj x u := fanRoot_spoke_iff.mpr ⟨hxu,hyu.symm⟩
  let f : (FanRoot G x y).Adj y s :=
    (fanRoot_adj_of_ne hys.symm hsx hys.ne.symm).symm
  let g : (FanRoot G x y).Adj u t :=
    (fanRoot_adj_of_ne hut.symm htx hty).symm
  obtain ⟨φ,γ,β,hpx,hpy,hyβ,hsβ,he⟩ :=
    owner_normalized hc hxy hx hy (by omega : G.degree s ≤ 5) hsx e f
  have hβγ : β ≠ γ := fun h => hpy (h ▸ hyβ)
  have hf := second_low_stem_gamma hc hxy hx hy (by omega : G.degree s ≤ 5) hsx
    φ γ hpx hpy f
  have hg := r36c_owner_retained_low_gamma hc hxy hx hu (by omega : G.degree t ≤ 5)
    htx φ γ hpx e (he.symm ▸ hyβ) (he.trans_ne hβγ) g
  have hst : s ≠ t := by
    intro h
    subst t
    exact φ.proper f.symm g.symm hyu (((φ.symmetric f).symm.trans hf).trans
      ((φ.symmetric g).symm.trans hg).symm)
  have htcard := φ.degree_add_fanMissing hxy t
  simp only [ht,htx,hty,or_self,ite_false,Nat.add_zero] at htcard
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((φ.retainedMissing univ t).erase β).card by
    by_cases h : β ∈ φ.retainedMissing univ t
    · rw [card_erase_of_mem h]; omega
    · rw [erase_eq_of_notMem h]; omega)
  obtain ⟨hkβ,hkm⟩ := mem_erase.mp hk
  have htk : φ.Missing t k := (mem_filter.mp hkm).2
  have hkγ : k ≠ γ := fun h => htk g.symm ((φ.symmetric g).symm.trans (hg.trans h.symm))
  have hxk := (root_coverage hc hxy hx hy φ γ hpx hpy k hkγ).resolve_right
    (fun h => hkβ (full_root_missing_unique hxy hy φ h hyβ))
  have hsk : ¬ φ.Missing s k := by
    intro hm
    have hl := second_low_stem_link hc hxy hx hy (by omega : G.degree s ≤ 5)
      hsx φ γ k hpx hpy f hm (Or.inl rfl) hxk
    have hl' := r36c_owner_retained_low_link hc hxy hx hy hu (by omega : G.degree t ≤ 5)
      htx φ γ k hpx hpy e (he.symm ▸ hyβ) (he.trans_ne hβγ)
      (he.trans_ne hkβ.symm) g htk
    exact φ.three_kempe_ends_separate hsx.symm htx.symm hst
      (NearOrbit.endpoint_of_missing_present φ hxk hpx)
      (NearOrbit.endpoint_of_missing_present φ hm (fun h => h f.symm ((φ.symmetric f).symm.trans hf)))
      (NearOrbit.endpoint_of_missing_present φ htk (fun h => h g.symm ((φ.symmetric g).symm.trans hg)))
      hl.symm hl'.symm
  have hscard := φ.degree_add_fanMissing hxy s
  simp only [hs,hsx,hys.ne.symm,or_self,ite_false,Nat.add_zero] at hscard
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < ((φ.retainedMissing univ s).erase β).card by
    rw [card_erase_of_mem (by simp [retainedMissing,hsβ])]; omega)
  obtain ⟨hlβ,hlm⟩ := mem_erase.mp hl
  have hsl := (mem_filter.mp hlm).2
  have hlγ : l ≠ γ := fun h => hsl f.symm ((φ.symmetric f).symm.trans (hf.trans h.symm))
  have hlk : l ≠ k := fun h => hsk (h ▸ hsl)
  have hxl := (root_coverage hc hxy hx hy φ γ hpx hpy l hlγ).resolve_right
    (fun h => hlβ (full_root_missing_unique hxy hy φ h hyβ))
  obtain ⟨ψ,hxp,hyp,hyγ,hsγ,hM,hcol,_⟩ :=
    special_swap_common hc hxy hx hy (by omega : G.degree s ≤ 5) hsx
      φ γ β hpx hpy hyβ hsβ f
  have heψ := (hcol x u hxy.ne hsx.symm e).trans he
  have hgψ := (hcol u t hyu.symm (by intro h; rw [h,hs] at hu; omega) g).trans hg
  have hxkψ := (hM x hxy.ne hsx.symm k).2 hxk
  have hxlψ := (hM x hxy.ne hsx.symm l).2 hxl
  have hxγψ : ¬ ψ.Missing x γ := fun h => hpx ((hM x hxy.ne hsx.symm γ).1 h)
  have hykψ : ¬ ψ.Missing y k := fun h => hkγ (full_root_missing_unique hxy hy ψ h hyγ)
  have htkψ := (hM t hty hst.symm k).2 htk
  have hfψ := second_low_stem_gamma hc hxy hx hy (by omega : G.degree s ≤ 5) hsx
    ψ β hxp hyp f
  have hslψ : ψ.Missing s l := by
    intro v a ha
    by_cases hv : v = y
    · subst v
      exact hlβ (ha.symm.trans ((ψ.symmetric f).symm.trans hfψ))
    · have hv' := a.ne.symm
      exact hsl a ((φ.symmetric a).trans ((hcol v s hv hv' a.symm).symm.trans
        ((ψ.symmetric a).symm.trans ha)))
  have hskψ : ¬ ψ.Missing s k := by
    intro hm
    exact hlk (card_le_one.mp (by
      have h := ψ.degree_add_fanMissing hxy s
      simp only [hs,hsx,hys.ne.symm,or_self,ite_false,Nat.add_zero] at h
      rw [card_erase_of_mem (show γ ∈ ψ.retainedMissing univ s by simp [retainedMissing,hsγ])]
      omega : ((ψ.retainedMissing univ s).erase γ).card ≤ 1)
      l (by simp [retainedMissing,hslψ,hlγ]) k (by simp [retainedMissing,hm,hkγ]))
  have hroot := root_link hc ψ k γ hxkψ hyγ
  have hsout := ψ.three_kempe_ends_separate hxy.ne hsx.symm hys.ne
    (NearOrbit.endpoint_of_missing_present ψ hxkψ hxγψ)
    (NearOrbit.endpoint_of_present_missing ψ hykψ hyγ)
    (NearOrbit.endpoint_of_present_missing ψ hskψ hsγ) hroot
  have htout := ψ.three_kempe_ends_separate hxy.ne htx.symm hty.symm
    (NearOrbit.endpoint_of_missing_present ψ hxkψ hxγψ)
    (NearOrbit.endpoint_of_present_missing ψ hykψ hyγ)
    (NearOrbit.endpoint_of_missing_present ψ htkψ (fun h => h g.symm ((ψ.symmetric g).symm.trans hgψ))) hroot
  let ρ := ψ.kempeSwap k γ x
  have hxβρ : ¬ ρ.Missing x β := fun h => hxp ((r36c_missing_iff_swap_other ψ k γ β x x hkβ.symm hβγ).1 h)
  have hyβρ : ¬ ρ.Missing y β := fun h => hyp ((r36c_missing_iff_swap_other ψ k γ β x y hkβ.symm hβγ).1 h)
  have hykρ := (ψ.missing_kempeSwap k γ k x y hroot).2 (by rw [Equiv.swap_apply_left]; exact hyγ)
  have hxlρ := (r36c_missing_iff_swap_other ψ k γ l x x hlk hlγ).2 hxlψ
  have hxkρ : ¬ ρ.Missing x k := fun h => hxγψ (by have hh := (ψ.missing_kempeSwap k γ k x x SimpleGraph.Reachable.rfl).1 h; rw [Equiv.swap_apply_left] at hh; exact hh)
  have hslρ := (ψ.missing_kempeSwap_of_not_reachable k γ l x s hsout).2 hslψ
  have hskρ : ¬ ρ.Missing s k := fun h => hskψ ((ψ.missing_kempeSwap_of_not_reachable k γ k x s hsout).1 h)
  have hylρ : ¬ ρ.Missing y l := fun h => hlk (full_root_missing_unique hxy hy ρ h hykρ)
  have heρ := (r36c_colour_swap_other ψ k γ x e (heψ.trans_ne hkβ.symm) (heψ.trans_ne hβγ)).trans heψ
  have hgρ := (ρ.symmetric g).trans ((ψ.kempeSwap_colour_of_not_reachable k γ g.symm htout).trans
    ((ψ.symmetric g).symm.trans hgψ))
  have hroot' := root_link hc ρ l k hxlρ hykρ
  have hsout' := ρ.three_kempe_ends_separate hxy.ne hsx.symm hys.ne
    (NearOrbit.endpoint_of_missing_present ρ hxlρ hxkρ)
    (NearOrbit.endpoint_of_present_missing ρ hylρ hykρ)
    (NearOrbit.endpoint_of_missing_present ρ hslρ hskρ) hroot'
  have hsy' : ¬ (ρ.twoColour l k).Reachable s y := fun h => hsout' (hroot'.trans h.symm)
  let χ := ρ.kempeSwap l k s
  have hxβχ : ¬ χ.Missing x β := fun h => hxβρ ((ρ.missing_kempeSwap_of_not_reachable l k β s x (fun h => hsout' h.symm)).1 h)
  have hyβχ : ¬ χ.Missing y β := fun h => hyβρ ((ρ.missing_kempeSwap_of_not_reachable l k β s y hsy').1 h)
  have hykχ := (ρ.missing_kempeSwap_of_not_reachable l k k s y hsy').2 hykρ
  have hskχ := (ρ.missing_kempeSwap l k k s s SimpleGraph.Reachable.rfl).2 (by rw [Equiv.swap_apply_right]; exact hslρ)
  have heχ := (r36c_colour_swap_other ρ l k s e (heρ.trans_ne hlβ.symm) (heρ.trans_ne hkβ.symm)).trans heρ
  have hgχ := (r36c_colour_swap_other ρ l k s g (hgρ.trans_ne hlγ.symm) (hgρ.trans_ne hkγ.symm)).trans hgρ
  obtain ⟨ω,hxω,hyω,hyβω,_,_,hcolω,_⟩ :=
    special_swap_common hc hxy hx hy (by omega : G.degree s ≤ 5) hsx χ β k
      hxβχ hyβχ hykχ hskχ f
  have heω := (hcolω x u hxy.ne hsx.symm e).trans heχ
  have hgω := (hcolω u t hyu.symm (by intro h; rw [h,hs] at hu; omega) g).trans hgχ
  exact hkγ (hgω.symm.trans (r36c_owner_retained_low_gamma hc hxy hx hu
    (by omega : G.degree t ≤ 5) htx ω k hxω e (heω.symm ▸ hyβω) (heω.trans_ne hkβ.symm) g)).symm

end Main7A2
#print axioms Main7A2.r36c_no_two_C5_centres
