import Main7A2.AuditR102ResidualSecondLock
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ResidualArms
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y h q w v z u : V} (P : ResidualArms G x y h q w v z u)
include P

/-- In the second residual form, a five-root arm colour is
impossible as soon as its endpoint has another five-root vacancy. -/
theorem no_y_arm_with_vacancy (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hj : φ.colour P.j ∈ commonPresent φ)
    (hl : φ.colour P.l ∈ commonPresent φ)
    (hg : φ.colour P.g = φ.colour P.l)
    (hk : φ.Missing y (φ.colour P.k)) {m : Fin 7}
    (hmy : φ.Missing y m) (hmu : φ.Missing u m) : False := by
  classical
  let t := φ.colour P.j
  have hht := P.second_case_missing hc φ hj hg
  have hut := P.second_case_arm_present hc φ hj hg hk
  have hhu : h ≠ u := by
    intro he
    have hd := P.root.dh
    rw [he] at hd
    have := P.du
    omega
  have hhm : ¬ φ.Missing h m := by
    intro hh
    obtain ⟨d,hd⟩ := six_missing_singleton P.root.edge P.root.dh P.root.hx P.root.eh.ne.symm φ
    have h1 : m ∈ φ.retainedMissing univ h := mem_filter.mpr ⟨mem_univ _,hh⟩
    have h2 : t ∈ φ.retainedMissing univ h := mem_filter.mpr ⟨mem_univ _,hht⟩
    rw [hd,mem_singleton] at h1 h2
    exact hmy P.j (h2.trans h1.symm)
  have hlock := P.second_case_six_lock hc φ hj hg hmy
  have hn : ¬ (φ.twoColour m t).Reachable u y := by
    intro hreach
    exact φ.three_kempe_ends_separate P.root.eh.ne P.huy.symm hhu
      (NearOrbit.endpoint_of_missing_present φ hmy (mem_filter.mp hj).2.2)
      (NearOrbit.endpoint_of_present_missing φ hhm hht)
      (NearOrbit.endpoint_of_missing_present φ hmu hut)
      hlock.symm hreach.symm
  let ψ := φ.kempeSwap m t u
  have hR := common_outside_swap_preserve hc P.root.edge φ hj (.inr rfl) hmy hn
  have hj' : ψ.colour P.j ∈ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable m t P.j hn]
    exact hj
  have hg' : ψ.colour P.g = ψ.colour P.l := by
    rw [φ.kempeSwap_colour_of_not_reachable m t P.l hn]
    by_cases hr : (φ.twoColour m t).Reachable u w
    · rw [φ.kempeSwap_colour_of_reachable m t P.g hr,hg,
        Equiv.swap_apply_of_ne_of_ne (hmy P.l) (φ.proper P.l P.j P.hvh.symm)]
    · rw [φ.kempeSwap_colour_of_not_reachable m t P.g hr,hg]
  have hkm : φ.colour P.k ≠ m := fun he => hmu P.k.symm ((φ.symmetric P.k.symm).trans he)
  have hkt : φ.colour P.k ≠ t := fun he => hk P.j he.symm
  have hK : ψ.colour P.k = φ.colour P.k := by
    by_cases hr : (φ.twoColour m t).Reachable u v
    · rw [φ.kempeSwap_colour_of_reachable m t P.k hr,Equiv.swap_apply_of_ne_of_ne hkm hkt]
    · exact φ.kempeSwap_colour_of_not_reachable m t P.k hr
  have hk' : ψ.Missing y (ψ.colour P.k) := by
    rw [hK]
    exact (φ.missing_kempeSwap_of_not_reachable m t _ u y hn).2 hk
  have hut' : ψ.Missing u (ψ.colour P.j) := by
    rw [φ.kempeSwap_colour_of_not_reachable m t P.j hn]
    exact (φ.missing_kempeSwap m t t u u SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hmu)
  exact P.second_case_arm_present hc ψ hj' hg' hk' hut'

/-- Prepare a second vacancy by a root-disjoint outside exchange.
The two common stem colours and the current arm stay fixed. -/
theorem no_y_arm (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hj : φ.colour P.j ∈ commonPresent φ)
    (hl : φ.colour P.l ∈ commonPresent φ)
    (hg : φ.colour P.g = φ.colour P.l)
    (hk : φ.Missing y (φ.colour P.k)) : False := by
  classical
  by_cases hex : ∃ m, φ.Missing y m ∧ φ.Missing u m
  · obtain ⟨m,hm,hu⟩ := hex
    exact P.no_y_arm_with_vacancy hc φ hj hl hg hk hm hu
  have hn : ∃ n, φ.Missing x n ∧ φ.Missing u n := by
    by_contra hnone
    have hsub : φ.retainedMissing univ u ⊆ commonPresent φ := by
      intro d hd
      have hm := (mem_filter.mp hd).2
      exact mem_filter.mpr ⟨mem_univ _,fun hx => hnone ⟨d,hx,hm⟩,fun hy => hex ⟨d,hy,hm⟩⟩
    have hc' := commonPresent_card hc P.root.edge φ
    rw [P.root.dx,P.root.dy] at hc'
    have hcnt := φ.degree_add_fanMissing P.root.edge u
    simp only [P.hux,P.huy,or_self,ite_false,Nat.add_zero] at hcnt
    have hle := card_le_card hsub
    have := P.du
    omega
  obtain ⟨n,hnx,hnu⟩ := hn
  have hcnt := φ.degree_add_fanMissing P.root.edge y
  simp only [P.root.dy,or_true,ite_true] at hcnt
  obtain ⟨m,hm,hmn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({φ.colour P.k}:Finset (Fin 7)).card < (φ.retainedMissing univ y).card by simp; omega)
  have hmy := (mem_filter.mp hm).2
  have hmk : m ≠ φ.colour P.k := fun he => hmn (by simp [he])
  have hkn : φ.colour P.k ≠ n := fun he => hnu P.k.symm ((φ.symmetric P.k.symm).trans he)
  obtain ⟨ψ,hX,hY,hkeep,hfix,_,_,hu'⟩ := quartic_exterior_swap hc P.root.edge P.hux P.huy φ hnx hmy (.inl hnu)
  have hR : commonPresent ψ = commonPresent φ := by
    ext c
    simp only [commonPresent,mem_filter,mem_univ,true_and]
    rw [hX c,hY c]
  have hj' : ψ.colour P.j ∈ commonPresent ψ := by rw [hR,hkeep P.j]; exact hj
  have hl' : ψ.colour P.l ∈ commonPresent ψ := by rw [hR,hkeep P.l]; exact hl
  have hg' : ψ.colour P.g = ψ.colour P.l := by
    have hG : φ.colour P.g ∈ commonPresent φ := hg.symm ▸ hl
    rw [hfix P.g (fun he => (mem_filter.mp hG).2.1 (he.symm ▸ hnx))
      (fun he => (mem_filter.mp hG).2.2 (he.symm ▸ hmy)),hkeep P.l,hg]
  have hk' : ψ.Missing y (ψ.colour P.k) := by
    rw [hfix P.k hkn hmk.symm]
    exact (hY _).2 hk
  exact P.no_y_arm_with_vacancy hc ψ hj' hl' hg' hk' ((hY _).2 hmy) (hu'.2 hnu)

/-- A six-root vacancy on the other arm can be transferred into
the five-root palette; first prepare a five-root vacancy if needed. -/
theorem no_x_arm_with_y_vacancy (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hj : φ.colour P.j ∈ commonPresent φ)
    (hl : φ.colour P.l ∈ commonPresent φ)
    (hg : φ.colour P.g = φ.colour P.l)
    (hk : φ.Missing x (φ.colour P.k)) {m : Fin 7}
    (hmy : φ.Missing y m) (hmu : φ.Missing u m) : False := by
  classical
  let n := φ.colour P.k
  obtain ⟨_,hsep⟩ := five_six_exterior_outside_swap hc P.root.edge φ P.hux P.huy hk hmy (.inr hmu)
  let ψ := φ.kempeSwap n m u
  have hR := common_palette_swap_outside hc P.root.edge φ u
    (fun h => (mem_filter.mp h).2.1 hk) (fun h => (mem_filter.mp h).2.2 hmy)
  have hj' : ψ.colour P.j ∈ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable n m P.j hsep]; exact hj
  have hl' : ψ.colour P.l ∈ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable n m P.l hsep]; exact hl
  have hgR : φ.colour P.g ∈ commonPresent φ := hg.symm ▸ hl
  have hg' : ψ.colour P.g = ψ.colour P.l := by
    rw [outside_swap_common_edge_fixed hc P.root.edge φ hk hmy u P.g hgR,
      φ.kempeSwap_colour_of_not_reachable n m P.l hsep,hg]
  have hK : ψ.colour P.k = m := by
    rw [ψ.symmetric P.k,φ.kempeSwap_colour_of_reachable n m P.k.symm SimpleGraph.Reachable.rfl,
      φ.symmetric P.k.symm]
    exact Equiv.swap_apply_left n m
  have hk' : ψ.Missing y (ψ.colour P.k) := by
    rw [hK]
    exact (φ.missing_kempeSwap_of_not_reachable n m m u y hsep).2 hmy
  exact P.no_y_arm hc ψ hj' hl' hg' hk'

theorem no_x_arm (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hj : φ.colour P.j ∈ commonPresent φ)
    (hl : φ.colour P.l ∈ commonPresent φ)
    (hg : φ.colour P.g = φ.colour P.l)
    (hk : φ.Missing x (φ.colour P.k)) : False := by
  classical
  by_cases hex : ∃ m, φ.Missing y m ∧ φ.Missing u m
  · obtain ⟨m,hm,hu⟩ := hex
    exact P.no_x_arm_with_y_vacancy hc φ hj hl hg hk hm hu
  have hn : ∃ n, φ.Missing x n ∧ φ.Missing u n := by
    by_contra hnone
    have hsub : φ.retainedMissing univ u ⊆ commonPresent φ := by
      intro d hd
      have hm := (mem_filter.mp hd).2
      exact mem_filter.mpr ⟨mem_univ _,fun hx => hnone ⟨d,hx,hm⟩,fun hy => hex ⟨d,hy,hm⟩⟩
    have hc' := commonPresent_card hc P.root.edge φ
    rw [P.root.dx,P.root.dy] at hc'
    have hcnt := φ.degree_add_fanMissing P.root.edge u
    simp only [P.hux,P.huy,or_self,ite_false,Nat.add_zero] at hcnt
    have hle := card_le_card hsub
    have := P.du
    omega
  obtain ⟨n,hnx,hnu⟩ := hn
  have hkn : φ.colour P.k ≠ n := fun he => hnu P.k.symm ((φ.symmetric P.k.symm).trans he)
  have hcnt := φ.degree_add_fanMissing P.root.edge y
  simp only [P.root.dy,or_true,ite_true] at hcnt
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  have hmy := (mem_filter.mp hm).2
  have hkm : φ.colour P.k ≠ m := fun he => hc.no_seven_colour ⟨φ.restoreEdge m (he ▸ hk) hmy⟩
  obtain ⟨ψ,hX,hY,hkeep,hfix,_,_,hu'⟩ := quartic_exterior_swap hc P.root.edge P.hux P.huy φ hnx hmy (.inl hnu)
  have hR : commonPresent ψ = commonPresent φ := by
    ext c
    simp only [commonPresent,mem_filter,mem_univ,true_and]
    rw [hX c,hY c]
  have hj' : ψ.colour P.j ∈ commonPresent ψ := by rw [hR,hkeep P.j]; exact hj
  have hl' : ψ.colour P.l ∈ commonPresent ψ := by rw [hR,hkeep P.l]; exact hl
  have hg' : ψ.colour P.g = ψ.colour P.l := by
    have hG : φ.colour P.g ∈ commonPresent φ := hg.symm ▸ hl
    rw [hfix P.g (fun he => (mem_filter.mp hG).2.1 (he.symm ▸ hnx))
      (fun he => (mem_filter.mp hG).2.2 (he.symm ▸ hmy)),hkeep P.l,hg]
  have hk' : ψ.Missing x (ψ.colour P.k) := by
    rw [hfix P.k hkn hkm]
    exact (hX _).2 hk
  exact P.no_x_arm_with_y_vacancy hc ψ hj' hl' hg' hk' ((hY _).2 hmy) (hu'.2 hnu)

theorem second_case_same_arm (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hj : φ.colour P.j ∈ commonPresent φ)
    (hl : φ.colour P.l ∈ commonPresent φ)
    (hg : φ.colour P.g = φ.colour P.l) : φ.colour P.k = φ.colour P.l := by
  have hK : φ.colour P.k ∈ commonPresent φ := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · exact fun h => P.no_x_arm hc φ hj hl hg h
    · exact fun h => P.no_y_arm hc φ hj hl hg h
  rw [P.common_pair hc φ hl hj,mem_insert,mem_singleton] at hK
  exact hK.resolve_right (fun he => φ.proper P.k P.j.symm P.huy
    (he.trans (φ.symmetric P.j.symm).symm))

end Main7A2.AuditSpecial.ResidualArms
#print axioms Main7A2.AuditSpecial.ResidualArms.no_y_arm_with_vacancy
#print axioms Main7A2.AuditSpecial.ResidualArms.no_y_arm
#print axioms Main7A2.AuditSpecial.ResidualArms.no_x_arm_with_y_vacancy
#print axioms Main7A2.AuditSpecial.ResidualArms.no_x_arm
#print axioms Main7A2.AuditSpecial.ResidualArms.second_case_same_arm
