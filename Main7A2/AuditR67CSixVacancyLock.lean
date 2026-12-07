import Main7A2.AuditR66TwoCSixCommon
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A retained C triangle and a common six stem cannot share a
missing colour of the five root, since the stem would be isolated. -/
theorem r67_C_six_no_shared_y (hc : SevenCritical G)
    (hz2 : (ActualClean G).card = 2)
    {x y w z s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hwC : w ∈ clmzC G) (hz : G.degree z = 3) (ezw : G.Adj z w)
    (hs : G.degree s = 6)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (l : (FanRoot G x y).Adj y s)
    (hf : φ.colour f ∉ commonPresent φ) (hl : φ.colour l ∈ commonPresent φ)
    {m : Fin 7} (hm : φ.Missing y m) (hmz : φ.Missing z m) (hms : φ.Missing s m) : False := by
  have hzy : z ≠ y := by intro h; rw [h,hy] at hz; omega
  have hzs : z ≠ s := by intro h; rw [h,hs] at hz; omega
  exact single_edge_component_separate φ l hm hms hzy hzs
    (r66_C_retained_link hc hz2 e hx hy hwC hz ezw φ f hf hl hm hmz)

/-- Transport a shared outside vacancy through the root chain;
the two exterior vertices cannot share any outside vacancy. -/
theorem r67_C_six_no_shared_outside (hc : SevenCritical G)
    (hz2 : (ActualClean G).card = 2)
    {x y w z s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hwC : w ∈ clmzC G) (hz : G.degree z = 3) (ezw : G.Adj z w)
    (hs : G.degree s = 6) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (l : (FanRoot G x y).Adj y s)
    (hf : φ.colour f ∉ commonPresent φ) (hl : φ.colour l ∈ commonPresent φ)
    {m : Fin 7} (hm : m ∉ commonPresent φ) (hmz : φ.Missing z m) (hms : φ.Missing s m) : False := by
  classical
  by_cases hmy : φ.Missing y m
  · exact r67_C_six_no_shared_y hc hz2 e hx hy hwC hz ezw hs φ f l hf hl hmy hmz hms
  have hmx : φ.Missing x m := by
    by_contra h
    exact hm (mem_filter.mpr ⟨mem_univ _,h,hmy⟩)
  have hzy : z ≠ y := by intro h; rw [h,hy] at hz; omega
  have hzx : z ≠ x := by intro h; rw [h,hx] at hz; omega
  have hycard := φ.degree_add_fanMissing e y
  simp only [hy,or_true,ite_true] at hycard
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  have hpy := (mem_filter.mp hp).2
  have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
  obtain ⟨hzsep,_⟩ := five_six_exterior_outside_swap hc e φ hzx hzy hmx hpy (.inl hmz)
  obtain ⟨hssep,_⟩ := five_six_exterior_outside_swap hc e φ hsx l.ne.symm hmx hpy (.inl hms)
  have hroot := φ.reachable_missing_of_uncolourable hc.no_seven_colour m p hmx hpy
  let ψ := φ.kempeSwap m p x
  have hf' := outside_swap_keeps_outside hc e φ x hm hpout f hf
  have hR := common_palette_swap_outside hc e φ x hm hpout
  have hl' : ψ.colour l ∈ commonPresent ψ := by
    rw [hR,outside_swap_common_edge_fixed hc e φ hmx hpy x l hl]
    exact hl
  have hmy' : ψ.Missing y m :=
    (φ.missing_kempeSwap m p m x y hroot).2 (by rw [Equiv.swap_apply_left]; exact hpy)
  have hmz' : ψ.Missing z m :=
    (φ.missing_kempeSwap_of_not_reachable m p m x z (fun h => hzsep h.symm)).2 hmz
  have hms' : ψ.Missing s m :=
    (φ.missing_kempeSwap_of_not_reachable m p m x s (fun h => hssep h.symm)).2 hms
  exact r67_C_six_no_shared_y hc hz2 e hx hy hwC hz ezw hs ψ f l hf' hl' hmy' hmz' hms'

/-- The common six leaf cannot miss either common colour.
The opposite common vacancy can be moved to a shared outside
vacancy without moving the retained C stem or its cubic end. -/
theorem r67_C_six_missing_outside (hc : SevenCritical G)
    (hz2 : (ActualClean G).card = 2)
    {x y w z s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hwC : w ∈ clmzC G) (hz : G.degree z = 3) (ezw : G.Adj z w)
    (hs : G.degree s = 6)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (l : (FanRoot G x y).Adj y s)
    (hf : φ.colour f ∉ commonPresent φ) (hl : φ.colour l ∈ commonPresent φ)
    {c : Fin 7} (hsc : φ.Missing s c) : c ∉ commonPresent φ := by
  classical
  intro hcR
  have hc' : c ≠ φ.colour l := fun h => hsc l.symm ((φ.symmetric l.symm).trans h.symm)
  have hcount := r66_C_retained_y_missing_count hc hz2 e hx hy hwC hz ezw φ f hf
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y ∩ φ.retainedMissing univ z).card by omega)
  have hmy := (mem_filter.mp (mem_inter.mp hm).1).2
  have hmz := (mem_filter.mp (mem_inter.mp hm).2).2
  have hzm := r66_C_retained_present hc hz2 e hx hy hwC hz ezw φ f hf c hcR
  have hlink := r66_C_retained_link hc hz2 e hx hy hwC hz ezw φ f hf hcR hmy hmz
  have hsm : ¬ φ.Missing s m := by
    intro h
    exact r67_C_six_no_shared_y hc hz2 e hx hy hwC hz ezw hs φ f l hf hl hmy hmz h
  have hzy : z ≠ y := by intro h; rw [h,hy] at hz; omega
  have hzs : z ≠ s := by intro h; rw [h,hs] at hz; omega
  have hsep : ¬ (φ.twoColour m c).Reachable s y := by
    intro h
    exact φ.three_kempe_ends_separate hzy.symm l.ne hzs
      (NearOrbit.endpoint_of_missing_present φ hmy (mem_filter.mp hcR).2.2)
      (NearOrbit.endpoint_of_missing_present φ hmz hzm)
      (NearOrbit.endpoint_of_present_missing φ hsm hsc) hlink.symm h.symm
  have hsepz : ¬ (φ.twoColour m c).Reachable s z := fun h => hsep (h.trans hlink)
  let ψ := φ.kempeSwap m c s
  have hR := common_outside_swap_preserve hc e φ hcR (.inr rfl) hmy hsep
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable m c f hsep]
    exact hf
  have hl' : ψ.colour l ∈ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable m c l hsep]
    exact hl
  have hmy' := (φ.missing_kempeSwap_of_not_reachable m c m s y hsep).2 hmy
  have hmz' := (φ.missing_kempeSwap_of_not_reachable m c m s z hsepz).2 hmz
  have hms' : ψ.Missing s m :=
    (φ.missing_kempeSwap m c m s s SimpleGraph.Reachable.rfl).2 (by
      rw [Equiv.swap_apply_left]; exact hsc)
  exact r67_C_six_no_shared_y hc hz2 e hx hy hwC hz ezw hs ψ f l hf' hl' hmy' hmz' hms'

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r67_C_six_no_shared_y
#print axioms Main7A2.AuditSpecial.r67_C_six_no_shared_outside
#print axioms Main7A2.AuditSpecial.r67_C_six_missing_outside
