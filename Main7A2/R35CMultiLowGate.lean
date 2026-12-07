import Main7A2.R35CRetainedLowNormalization
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.AuditReceiver
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem keep_gamma {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    (m γ : Fin 7) (t v : V) (hp : ¬ φ.Missing v γ)
    (hsep : φ.Missing v m → ¬ (φ.twoColour m γ).Reachable t v) :
    ¬ (φ.kempeSwap m γ t).Missing v γ := by
  intro h
  by_cases hr : (φ.twoColour m γ).Reachable t v
  · have hm := (φ.missing_kempeSwap m γ γ t v hr).1 h
    exact hsep (by simpa only [Equiv.swap_apply_right] using hm) hr
  · exact hp ((φ.missing_kempeSwap_of_not_reachable m γ γ t v hr).1 h)

/-- On a normalized surviving arm the leg cannot use beta: that
would make a third endpoint on the true (stem,beta) root chain. -/
theorem normalized_leg_ne_beta (hc : SevenCritical G) {x y w z : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hxz : x ≠ z) (hyz : y ≠ z)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ β : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ) (hβ : φ.Missing y β)
    (e : (FanRoot G x y).Adj y w) (heγ : φ.colour e ≠ γ)
    (f : (FanRoot G x y).Adj z w) (hzc : φ.Missing z (φ.colour e)) :
    φ.colour f ≠ β := by
  intro hf
  let c := φ.colour e
  have hxc : φ.Missing x c :=
    (root_coverage hc hxy hx hy φ γ hpx hpy c heγ).resolve_right (fun h => h e rfl)
  have hxb : ¬ φ.Missing x β := fun h => hc.no_seven_colour ⟨φ.restoreEdge β h hβ⟩
  have hl := φ.reachable_missing_of_uncolourable hc.no_seven_colour c β hxc hβ
  have hzβ : ¬ φ.Missing z β := fun h => h f hf
  have hzy : (φ.twoColour c β).Reachable y z :=
    (show (φ.twoColour c β).Adj y w from ⟨e,.inl rfl⟩).reachable.trans
      (show (φ.twoColour c β).Adj z w from ⟨f,.inr hf⟩).reachable.symm
  exact φ.three_kempe_ends_separate hxy.ne hxz hyz
    (NearOrbit.endpoint_of_missing_present φ hxc hxb)
    (NearOrbit.endpoint_of_present_missing φ (fun h => h e rfl) hβ)
    (NearOrbit.endpoint_of_missing_present φ hzc hzβ) hl (hl.trans hzy)

/-- If a non-gamma arm has been normalized, a second gamma arm may
miss only the stem and the first leg colours. -/
theorem normalized_second_arm_missing (hc : SevenCritical G) {x y w z t : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxt : x ≠ t) (hyt : y ≠ t) (hzt : z ≠ t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y w) (heγ : φ.colour e ≠ γ)
    (f : (FanRoot G x y).Adj z w) (hfγ : φ.colour f ≠ γ)
    (j : (FanRoot G x y).Adj t w) (hjγ : φ.colour j = γ)
    (hzg : φ.Missing z γ) (hzc : φ.Missing z (φ.colour e)) :
    ∀ m, φ.Missing t m → m = φ.colour e ∨ m = φ.colour f := by
  classical
  intro m htm
  by_contra hn
  push Not at hn
  obtain ⟨hmc,hmf⟩ := hn
  have hmg : m ≠ γ := fun h => htm j (hjγ.trans h.symm)
  have hz5 : G.degree z = 5 := by
    by_contra h
    exact hfγ (AuditTight.remote_low_arm_colour hc hxy hx hy (by omega) hxw hxz hyz φ γ hpx hpy e heγ f)
  have hcount := φ.degree_add_fanMissing hxy z
  simp only [hz5,hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hcount
  have hset : φ.retainedMissing univ z = {γ,φ.colour e} := by
    symm
    apply eq_of_subset_of_card_le
    · intro c hc'
      simp only [mem_insert,mem_singleton] at hc'
      rcases hc' with rfl | rfl
      · simp [retainedMissing,hzg]
      · simp [retainedMissing,hzc]
    · rw [card_pair heγ.symm]
      omega
  have hzm : ¬ φ.Missing z m := by
    intro h
    have hm : m ∈ φ.retainedMissing univ z := by simp [retainedMissing,h]
    rw [hset] at hm
    simpa [hmg,hmc] using hm
  obtain ⟨r,hr,hmr,hgr,hrz,hrt⟩ :
      ∃ r : V, (r = x ∨ r = y) ∧ φ.Missing r m ∧ ¬ φ.Missing r γ ∧ r ≠ z ∧ r ≠ t := by
    rcases root_coverage hc hxy hx hy φ γ hpx hpy m hmg with h | h
    · exact ⟨x,.inl rfl,h,hpx,hxz,hxt⟩
    · exact ⟨y,.inr rfl,h,hpy,hyz,hyt⟩
  have hlink := retained_five_arm_link hc hxy hx hy hz hxw hxz hyz φ γ m
    hpx hpy e heγ f hfγ hmc.symm hmf.symm hzm hr hmr
  have hsep : ¬ (φ.twoColour m γ).Reachable t r := by
    intro h
    exact φ.three_kempe_ends_separate hrz hrt hzt
      (NearOrbit.endpoint_of_missing_present φ hmr hgr)
      (NearOrbit.endpoint_of_present_missing φ hzm hzg)
      (NearOrbit.endpoint_of_missing_present φ htm (fun h => h j hjγ))
      hlink.symm h.symm
  have sep (v : V) (hv : v = x ∨ v = y) (hmv : φ.Missing v m) :
      ¬ (φ.twoColour m γ).Reachable t v := by
    have heq : v = r := by
      rcases hv with hv | hv <;> rcases hr with hr | hr
      · exact hv.trans hr.symm
      · subst v; subst r
        exact False.elim (hc.no_seven_colour ⟨φ.restoreEdge m hmv hmr⟩)
      · subst v; subst r
        exact False.elim (hc.no_seven_colour ⟨φ.restoreEdge m hmr hmv⟩)
      · exact hv.trans hr.symm
    simpa [heq] using hsep
  let ψ := φ.kempeSwap m γ t
  have hx' := keep_gamma φ m γ t x hpx (sep x (.inl rfl))
  have hy' := keep_gamma φ m γ t y hpy (sep y (.inr rfl))
  have he' : ψ.colour e ≠ γ := fun h =>
    heγ (((kempe_colour_fixed_iff φ m γ (φ.colour e) t hmc.symm heγ e).2 rfl).symm.trans h)
  have hf' : ψ.colour f ≠ γ := by
    intro h
    have he := (kempe_colour_fixed_iff φ m γ (φ.colour f) t hmf.symm hfγ f).2 rfl
    exact hfγ (he.symm.trans h)
  have hj' : ψ.colour j = m := by
    rw [φ.kempeSwap_colour_of_reachable m γ j SimpleGraph.Reachable.rfl,hjγ,Equiv.swap_apply_right]
  exact no_two_retained_low_legs hc hxy hx hy hz ht hxw hxz hyz hxt hyt hzt
    ψ γ hx' hy' e he' f j hf' (hj'.trans_ne hmg)

/-- The exact mixed low-arm gate: no two physical low arms can
be attached to a retained stem in any real cubic-full table. -/
theorem no_two_low_legs_on_retained_stem (hc : SevenCritical G) {x y w z t : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxt : x ≠ t) (hyt : y ≠ t) (hzt : z ≠ t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y w) (heγ : φ.colour e ≠ γ)
    (f : (FanRoot G x y).Adj z w) (j : (FanRoot G x y).Adj t w) : False := by
  classical
  have mixed (z t : V) (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
      (hxz : x ≠ z) (hyz : y ≠ z) (hxt : x ≠ t) (hyt : y ≠ t) (hzt : z ≠ t)
      (f : (FanRoot G x y).Adj z w) (j : (FanRoot G x y).Adj t w)
      (hfγ : φ.colour f ≠ γ) (hjγ : φ.colour j = γ) : False := by
    have hcount := φ.degree_add_fanMissing hxy y
    simp only [hy,or_true,ite_true] at hcount
    obtain ⟨β,hβ⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
    have hmy := (mem_filter.mp hβ).2
    obtain ⟨ψ,hX,hY,he,hf,hzg,hzc,hG⟩ :=
      normalize_retained_five_arm hc hxy hx hy hz hxw hxz hyz φ γ β hpx hpy hmy e heγ f hfγ
    have hx' : ¬ ψ.Missing x γ := fun h => hpx ((hX γ).1 h)
    have hy' : ¬ ψ.Missing y γ := fun h => hpy ((hY γ).1 h)
    have hβ' := (hY β).2 hmy
    have heγ' := he.trans_ne heγ
    have hj' := (hG j).2 hjγ
    have hzc' : ψ.Missing z (ψ.colour e) := he.symm ▸ hzc
    let c := ψ.colour e
    let g := ψ.colour f
    have hcβ : c ≠ β := fun h => hβ' e h
    have hgβ : g ≠ β := normalized_leg_ne_beta hc hxy hx hy hxz hyz ψ γ β hx' hy' hβ' e heγ' f hzc'
    have hgc : g ≠ c := fun h => hzc' f h
    have restr := normalized_second_arm_missing hc hxy hx hy hz ht hxw hxz hyz hxt hyt hzt ψ γ hx' hy' e heγ' f hf j hj' hzg hzc'
    have hset : ψ.retainedMissing univ t = {c,g} := by
      apply eq_of_subset_of_card_le
      · intro m hm
        exact mem_insert.mpr ((restr m (mem_filter.mp hm).2).imp id mem_singleton.mpr)
      · have hM := ψ.degree_add_fanMissing hxy t
        simp only [hxt.symm,hyt.symm,or_self,ite_false,Nat.add_zero] at hM
        rw [card_pair hgc.symm]
        omega
    have htg : ψ.Missing t g := by
      have hm : g ∈ ψ.retainedMissing univ t := by rw [hset]; simp
      exact (mem_filter.mp hm).2
    have htβ : ¬ ψ.Missing t β := by
      intro h
      rcases restr β h with h | h
      · exact hcβ h.symm
      · exact hgβ h.symm
    have hyg : ¬ ψ.Missing y g := by
      intro h
      have hcount := ψ.degree_add_fanMissing hxy y
      simp only [hy,or_true,ite_true] at hcount
      have hcard : (ψ.retainedMissing univ y).card ≤ 1 := by omega
      exact hgβ (card_le_one.mp hcard g (by simp [retainedMissing,h]) β (by simp [retainedMissing,hβ']))
    have hxg : ψ.Missing x g :=
      (root_coverage hc hxy hx hy ψ γ hx' hy' g hf).resolve_right hyg
    obtain ⟨hX',hY'⟩ := root_pair_endpoint_away hc hxy hxt.symm hyt.symm ψ g β hxg hβ' (.inl ⟨htg,htβ⟩)
    let ρ := ψ.kempeSwap g β t
    have hγβ : γ ≠ β := fun h => hy' (h.symm ▸ hβ')
    have hρx : ¬ ρ.Missing x γ := fun h => hx' ((ψ.missing_kempeSwap_of_not_reachable g β γ t x hX').1 h)
    have hρy : ¬ ρ.Missing y γ := fun h => hy' ((ψ.missing_kempeSwap_of_not_reachable g β γ t y hY').1 h)
    have hρβ := (ψ.missing_kempeSwap_of_not_reachable g β β t y hY').2 hβ'
    have hρe : ρ.colour e = c := ψ.kempeSwap_colour_of_not_reachable g β e hY'
    have hρf : ρ.colour f ≠ γ := fun h => hf ((kempe_colour_fixed_iff ψ g β γ t hf.symm hγβ f).1 h)
    have hρj := (kempe_colour_fixed_iff ψ g β γ t hf.symm hγβ j).2 hj'
    have hρzg := (kempe_missing_fixed_iff ψ g β γ t z hf.symm hγβ).2 hzg
    have hρzc : ρ.Missing z (ρ.colour e) := by
      rw [hρe]
      exact (kempe_missing_fixed_iff ψ g β c t z hgc.symm hcβ).2 hzc'
    have hρtβ : ρ.Missing t β :=
      (ψ.missing_kempeSwap g β β t t SimpleGraph.Reachable.rfl).2 (by rw [Equiv.swap_apply_right]; exact htg)
    have hrestr := normalized_second_arm_missing hc hxy hx hy hz ht hxw hxz hyz hxt hyt hzt ρ γ hρx hρy e (hρe.trans_ne heγ') f hρf j hρj hρzg hρzc β hρtβ
    rcases hrestr with h | h
    · exact hcβ (h.trans hρe).symm
    · exact (normalized_leg_ne_beta hc hxy hx hy hxz hyz ρ γ β hρx hρy hρβ e (hρe.trans_ne heγ') f hρzc) h.symm
  by_cases hf : φ.colour f = γ
  · have hj : φ.colour j ≠ γ := by
      intro h
      exact φ.proper f.symm j.symm hzt ((φ.symmetric f).symm.trans (hf.trans (h.symm.trans (φ.symmetric j))))
    exact mixed t z ht hz hxt hyt hxz hyz hzt.symm j f hj hf
  · by_cases hj : φ.colour j = γ
    · exact mixed z t hz ht hxz hyz hxt hyt hzt f j hf hj
    · exact no_two_retained_low_legs hc hxy hx hy hz ht hxw hxz hyz hxt hyt hzt φ γ hpx hpy e heγ f j hf hj

end Main7A2.AuditReceiver
#print axioms Main7A2.AuditReceiver.normalized_leg_ne_beta
#print axioms Main7A2.AuditReceiver.normalized_second_arm_missing
#print axioms Main7A2.AuditReceiver.no_two_low_legs_on_retained_stem
