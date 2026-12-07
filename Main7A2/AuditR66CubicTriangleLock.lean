import Main7A2.AuditR66CubicTriangleProjection
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r66_C_retained_present (hc : SevenCritical G)
    (hz2 : (ActualClean G).card = 2)
    {x y w z : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hwC : w ∈ clmzC G) (hz : G.degree z = 3) (ezw : G.Adj z w)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ∉ commonPresent φ) :
    ∀ c ∈ commonPresent φ, ¬ φ.Missing z c := by
  classical
  have hw := ((mem_clmzC G w).1 hwC).1
  have hxw : x ≠ w := by intro h; rw [h,hw] at hx; omega
  have eyw := (fanRoot_adj_iff.mp f).1
  let N := (G.neighborFinset z).erase w
  have hN : N.card = 2 := by
    dsimp [N]
    rw [card_erase_of_mem ((G.mem_neighborFinset z w).2 ezw),SimpleGraph.card_neighborFinset_eq_degree,hz]
  obtain ⟨u,v,huv,hNv⟩ := card_eq_two.mp hN
  have data (a : V) (ha : a ∈ N) :
      G.Adj w a ∧ G.degree a = 7 ∧ G.Adj a z := by
    obtain ⟨haw,haz⟩ := mem_erase.mp ha
    have eza := (G.mem_neighborFinset z a).1 haz
    obtain ⟨ewa,ha7,_⟩ := C5_two_clean_private_stars hc ezw hz hwC hy eyw.symm hz2 a eza haw
    exact ⟨ewa,ha7,eza.symm⟩
  obtain ⟨ewu,hu,euz⟩ := data u (by rw [hNv]; simp)
  obtain ⟨ewv,hv,evz⟩ := data v (by rw [hNv]; simp)
  have hxu : x ≠ u := by intro h; rw [h,hu] at hx; omega
  have hxv : x ≠ v := by intro h; rw [h,hv] at hx; omega
  have hyu : y ≠ u := by intro h; rw [h,hu] at hy; omega
  have hyv : y ≠ v := by intro h; rw [h,hv] at hy; omega
  exact r66_retained_two_triangles_present hc e hx hy hw hu hv hz huv φ f
    (fanRoot_adj_of_ne ezw.symm hxw.symm f.ne.symm)
    (fanRoot_adj_of_ne ewu hxw.symm f.ne.symm)
    (fanRoot_adj_of_ne euz hxu.symm hyu.symm)
    (fanRoot_adj_of_ne ewv hxw.symm f.ne.symm)
    (fanRoot_adj_of_ne evz hxv.symm hyv.symm) hf

theorem r66_C_retained_link (hc : SevenCritical G)
    (hz2 : (ActualClean G).card = 2)
    {x y w z : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hwC : w ∈ clmzC G) (hz : G.degree z = 3) (ezw : G.Adj z w)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ∉ commonPresent φ)
    {m c : Fin 7} (hcR : c ∈ commonPresent φ) (hm : φ.Missing y m)
    (hmz : φ.Missing z m) :
    (φ.twoColour m c).Reachable z y := by
  classical
  by_contra hsep
  let ψ := φ.kempeSwap m c z
  have hR := common_outside_swap_preserve hc e φ hcR (.inr rfl) hm hsep
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable m c f hsep]
    exact hf
  have hmiss : ψ.Missing z c :=
    (φ.missing_kempeSwap m c c z z SimpleGraph.Reachable.rfl).2 (by
      rw [Equiv.swap_apply_right]; exact hmz)
  exact r66_C_retained_present hc hz2 e hx hy hwC hz ezw ψ f hf' c (hR.symm ▸ hcR) hmiss

/-- Among three five-root missing colours, at least two are
missing at a retained cubic triangle end. -/
theorem r66_C_retained_y_missing_count (hc : SevenCritical G)
    (hz2 : (ActualClean G).card = 2)
    {x y w z : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hwC : w ∈ clmzC G) (hz : G.degree z = 3) (ezw : G.Adj z w)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ∉ commonPresent φ) :
    2 ≤ (φ.retainedMissing univ y ∩ φ.retainedMissing univ z).card := by
  classical
  let A := φ.retainedMissing univ y
  let B := φ.retainedMissing univ z
  let K := (univ : Finset (Fin 7)) \ commonPresent φ
  have hxz : x ≠ z := by intro h; rw [h,hz] at hx; omega
  have hyz : y ≠ z := by intro h; rw [h,hz] at hy; omega
  have ha := φ.degree_add_fanMissing e y
  simp only [hy,or_true,ite_true] at ha
  have hb := φ.degree_add_fanMissing e z
  simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero,hz] at hb
  have hk : K.card = 5 := by
    have h := commonPresent_card hc e φ
    rw [hx,hy] at h
    dsimp [K]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have hsub : A ∪ B ⊆ K := by
    intro m hm
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro h
    rcases mem_union.mp hm with hA | hB
    · exact (mem_filter.mp h).2.2 (mem_filter.mp hA).2
    · exact r66_C_retained_present hc hz2 e hx hy hwC hz ezw φ f hf m h (mem_filter.mp hB).2
  have hU := card_le_card hsub
  have hI := card_union_add_card_inter A B
  change 5 + A.card = 8 at ha
  change 3 + B.card = 7 at hb
  change 2 ≤ (A ∩ B).card
  omega

theorem r66_retained_C_pair_impossible (hc : SevenCritical G)
    (h5 : AllC5 G) (hz2 : (ActualClean G).card = 2)
    {x y w u : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hwC : w ∈ clmzC G) (huC : u ∈ clmzC G) (hwu : w ≠ u)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (j : (FanRoot G x y).Adj y u)
    (hf : φ.colour f ∉ commonPresent φ) (hj : φ.colour j ∉ commonPresent φ) : False := by
  classical
  obtain ⟨z,a,hz,ha,ezw,_⟩ := h5 w hwC
  obtain ⟨t,b,ht,hb,etu,_⟩ := h5 u huC
  have hzt : z ≠ t := by
    intro h
    subst t
    have hcard := C5_cubic_multiplicity_le_one_of_two_clean hc h5 hz2 hz
    exact hwu (card_le_one.mp hcard w
      (mem_filter.mpr ⟨(G.mem_neighborFinset z w).2 ezw,hwC⟩) u
      (mem_filter.mpr ⟨(G.mem_neighborFinset z u).2 etu,huC⟩))
  have hA := r66_C_retained_y_missing_count hc hz2 e hx hy hwC hz ezw φ f hf
  have hB := r66_C_retained_y_missing_count hc hz2 e hx hy huC ht etu φ j hj
  let A := φ.retainedMissing univ y ∩ φ.retainedMissing univ z
  let B := φ.retainedMissing univ y ∩ φ.retainedMissing univ t
  have hsub : A ∪ B ⊆ φ.retainedMissing univ y := by
    intro m hm
    rcases mem_union.mp hm with h | h <;> exact (mem_inter.mp h).1
  have hU := card_le_card hsub
  have hycard := φ.degree_add_fanMissing e y
  simp only [hy,or_true,ite_true] at hycard
  have hI := card_union_add_card_inter A B
  change 2 ≤ A.card at hA
  change 2 ≤ B.card at hB
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  have hmy := (mem_filter.mp (mem_inter.mp (mem_inter.mp hm).1).1).2
  have hmz := (mem_filter.mp (mem_inter.mp (mem_inter.mp hm).1).2).2
  have hmt := (mem_filter.mp (mem_inter.mp (mem_inter.mp hm).2).2).2
  have hc2 := commonPresent_card hc e φ
  rw [hx,hy] at hc2
  obtain ⟨c,hcR⟩ := card_pos.mp (show 0 < (commonPresent φ).card by omega)
  have hyz : y ≠ z := by intro h; rw [h,hz] at hy; omega
  have hyt : y ≠ t := by intro h; rw [h,ht] at hy; omega
  exact φ.three_kempe_ends_separate hyz hyt hzt
    (NearOrbit.endpoint_of_missing_present φ hmy (mem_filter.mp hcR).2.2)
    (NearOrbit.endpoint_of_missing_present φ hmz (r66_C_retained_present hc hz2 e hx hy hwC hz ezw φ f hf c hcR))
    (NearOrbit.endpoint_of_missing_present φ hmt (r66_C_retained_present hc hz2 e hx hy huC ht etu φ j hj c hcR))
    (r66_C_retained_link hc hz2 e hx hy hwC hz ezw φ f hf hcR hmy hmz).symm
    (r66_C_retained_link hc hz2 e hx hy huC ht etu φ j hj hcR hmy hmt).symm

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r66_C_retained_present
#print axioms Main7A2.AuditSpecial.r66_C_retained_link
#print axioms Main7A2.AuditSpecial.r66_C_retained_y_missing_count
#print axioms Main7A2.AuditSpecial.r66_retained_C_pair_impossible
