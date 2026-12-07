import Main7A2.AuditR66TwoCSixCommon
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A common six stem cannot share a five-root vacancy with the
cubic endpoint of a retained C stem. -/
theorem r42c_common_six_cubic_no_shared_y (hc : SevenCritical G)
    (hz2 : (ActualClean G).card = 2)
    {x y w z s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hwC : w ∈ clmzC G) (hz : G.degree z = 3) (ezw : G.Adj z w)
    (hs : G.degree s = 6)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ∉ commonPresent φ)
    (l : (FanRoot G x y).Adj y s) (hl : φ.colour l ∈ commonPresent φ)
    {m : Fin 7} (hmy : φ.Missing y m) (hms : φ.Missing s m) (hmz : φ.Missing z m) : False := by
  have hsz : s ≠ z := by intro h; rw [h,hz] at hs; omega
  have hyz : y ≠ z := by intro h; rw [h,hz] at hy; omega
  exact (single_edge_component_separate φ l hmy hms hyz.symm hsz.symm)
    (r66_C_retained_link hc hz2 e hx hy hwC hz ezw φ f hf hl hmy hmz)

/-- The missing colour of a common six leaf is never a common
colour. Swap the exterior component of its missing colour with
a shared y/cubic vacancy, without touching the two locked ends. -/
theorem r42c_common_six_missing_outside (hc : SevenCritical G)
    (hz2 : (ActualClean G).card = 2)
    {x y w z s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hwC : w ∈ clmzC G) (hz : G.degree z = 3) (ezw : G.Adj z w)
    (hs : G.degree s = 6)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ∉ commonPresent φ)
    (l : (FanRoot G x y).Adj y s) (hl : φ.colour l ∈ commonPresent φ)
    {b : Fin 7} (hsb : φ.Missing s b) : b ∉ commonPresent φ := by
  classical
  intro hb
  have hcount := r66_C_retained_y_missing_count hc hz2 e hx hy hwC hz ezw φ f hf
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y ∩ φ.retainedMissing univ z).card by omega)
  have hmy := (mem_filter.mp (mem_inter.mp hm).1).2
  have hmz := (mem_filter.mp (mem_inter.mp hm).2).2
  have hsz : s ≠ z := by intro h; rw [h,hz] at hs; omega
  have hyz : y ≠ z := by intro h; rw [h,hz] at hy; omega
  have hmb : m ≠ b := fun h => (mem_filter.mp hb).2.2 (h ▸ hmy)
  have hsm : ¬ φ.Missing s m := by
    intro h
    have hmiss := φ.degree_add_fanMissing e s
    have hsx : s ≠ x := by
      intro h
      subst s
      exact (fanRoot_adj_iff.mp l).2 (Sym2.eq_swap (a := y) (b := x))
    simp only [hs,hsx,l.ne.symm,or_self,ite_false,Nat.add_zero] at hmiss
    have hsub : ({m,b}:Finset (Fin 7)) ⊆ φ.retainedMissing univ s := by
      intro c hc'
      simp only [mem_insert,mem_singleton] at hc'
      rcases hc' with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _,by assumption⟩
    have h := card_le_card hsub
    rw [card_pair hmb] at h
    omega
  have hzy := r66_C_retained_link hc hz2 e hx hy hwC hz ezw φ f hf hb hmy hmz
  have hsep : ¬ (φ.twoColour m b).Reachable s y := by
    intro h
    exact φ.three_kempe_ends_separate l.ne hyz hsz
      (NearOrbit.endpoint_of_missing_present φ hmy (mem_filter.mp hb).2.2)
      (NearOrbit.endpoint_of_present_missing φ hsm hsb)
      (NearOrbit.endpoint_of_missing_present φ hmz (r66_C_retained_present hc hz2 e hx hy hwC hz ezw φ f hf b hb))
      h.symm hzy.symm
  have hsepz : ¬ (φ.twoColour m b).Reachable s z := fun h => hsep (h.trans hzy)
  let ψ := φ.kempeSwap m b s
  have hR := common_outside_swap_preserve hc e φ hb (.inr rfl) hmy hsep
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable m b f hsep]
    exact hf
  have hl' : ψ.colour l ∈ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable m b l hsep]
    exact hl
  have hmy' := (φ.missing_kempeSwap_of_not_reachable m b m s y hsep).2 hmy
  have hmz' := (φ.missing_kempeSwap_of_not_reachable m b m s z hsepz).2 hmz
  have hms' : ψ.Missing s m :=
    (φ.missing_kempeSwap m b m s s SimpleGraph.Reachable.rfl).2 (by
      rw [Equiv.swap_apply_left]; exact hsb)
  exact r42c_common_six_cubic_no_shared_y hc hz2 e hx hy hwC hz ezw hs ψ f hf' l hl' hmy' hms' hmz'

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r42c_common_six_cubic_no_shared_y
#print axioms Main7A2.AuditSpecial.r42c_common_six_missing_outside
