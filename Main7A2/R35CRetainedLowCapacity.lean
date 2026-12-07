import Main7A2.AuditRemotePresentFive
import Main7A2.NearOrbitPhysicalSlots
open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditReceiver
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.AuditReceiver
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


/-- A surviving low arm of a retained stem has degree five and
misses gamma. Every other present non-stem, non-leg colour links
to its missing root. -/
theorem retained_five_arm_link (hc : SevenCritical G) {x y w z r : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hz : G.degree z ≤ 5) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ m : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y w) (heγ : φ.colour e ≠ γ)
    (f : (FanRoot G x y).Adj z w) (hfγ : φ.colour f ≠ γ)
    (hem : φ.colour e ≠ m) (hfm : φ.colour f ≠ m)
    (hzm : ¬ φ.Missing z m)
    (hr : r = x ∨ r = y) (hm : φ.Missing r m) :
    (φ.twoColour m γ).Reachable z r := by
  classical
  have hzg : φ.Missing z γ := by
    by_contra hn
    exact hfγ (AuditTight.remote_present_arm_colour_le_five hc hxy hx hy hz hxw hxz hyz φ γ hpx hpy e heγ f hn)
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
  have hx' : ¬ ψ.Missing x γ := swap_gamma_present φ m γ z x hpx (hsep x (.inl rfl))
  have hy' : ¬ ψ.Missing y γ := swap_gamma_present φ m γ z y hpy (hsep y (.inr rfl))
  have he' : ψ.colour e = φ.colour e := by
    by_cases h : (φ.twoColour m γ).Reachable z y
    · rw [φ.kempeSwap_colour_of_reachable m γ e h]
      exact Equiv.swap_apply_of_ne_of_ne hem heγ
    · exact φ.kempeSwap_colour_of_not_reachable m γ e h
  have hf' : ψ.colour f = φ.colour f := by
    rw [φ.kempeSwap_colour_of_reachable m γ f SimpleGraph.Reachable.rfl]
    exact Equiv.swap_apply_of_ne_of_ne hfm hfγ
  have hzg' : ¬ ψ.Missing z γ := by
    intro h
    have hh := (φ.missing_kempeSwap m γ γ z z SimpleGraph.Reachable.rfl).1 h
    rw [Equiv.swap_apply_right] at hh
    exact hzm hh
  exact hfγ (hf'.symm.trans (AuditTight.remote_present_arm_colour_le_five hc hxy hx hy hz hxw hxz hyz ψ γ hx' hy' e (he'.trans_ne heγ) f hzg'))

/-- All surviving low arms on a non-gamma stem carry at least three
present root-link colours, excluding the stem and leg. -/
theorem retained_five_arm_slots (hc : SevenCritical G) {x y w z : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hz : G.degree z ≤ 5) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y w) (heγ : φ.colour e ≠ γ)
    (f : (FanRoot G x y).Adj z w) (hfγ : φ.colour f ≠ γ) :
    ∃ L : Finset (Fin 7), 3 ≤ L.card ∧
      ∀ m ∈ L, m ≠ γ ∧ m ≠ φ.colour e ∧
        ¬ φ.Missing z m ∧ φ.Missing z γ ∧
        ∀ r : V, (r = x ∨ r = y) → φ.Missing r m → (φ.twoColour m γ).Reachable z r := by
  classical
  have hz5 : G.degree z = 5 := by
    by_contra h
    exact hfγ (AuditTight.remote_low_arm_colour hc hxy hx hy (by omega) hxw hxz hyz φ γ hpx hpy e heγ f)
  have hzg : φ.Missing z γ := by
    by_contra hn
    exact hfγ (AuditTight.remote_present_arm_colour_le_five hc hxy hx hy hz hxw hxz hyz φ γ hpx hpy e heγ f hn)
  let M := φ.retainedMissing univ z
  let A := (univ : Finset (Fin 7)) \ M
  let L := (A.erase (φ.colour e)).erase (φ.colour f)
  have hM := φ.degree_add_fanMissing hxy z
  simp only [hz5,hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hM
  change 5 + M.card = 7 at hM
  have hA : A.card = 5 := by
    dsimp [A]
    rw [card_sdiff_of_subset (subset_univ M),card_univ,Fintype.card_fin]
    omega
  have herase (S : Finset (Fin 7)) (a : Fin 7) : S.card ≤ (S.erase a).card + 1 := by
    by_cases h : a ∈ S
    · exact le_of_eq (card_erase_add_one h).symm
    · simp [erase_eq_of_notMem h]
  have hL : 3 ≤ L.card := by
    have h := herase A (φ.colour e)
    have h' := herase (A.erase (φ.colour e)) (φ.colour f)
    change 3 ≤ ((A.erase (φ.colour e)).erase (φ.colour f)).card
    omega
  refine ⟨L,hL,?_⟩
  intro m hm
  obtain ⟨hmf,hm'⟩ := mem_erase.mp hm
  obtain ⟨hme,hmA⟩ := mem_erase.mp hm'
  have hzm : ¬ φ.Missing z m := fun h => (mem_sdiff.mp hmA).2 (by simp [M,retainedMissing,h])
  refine ⟨fun h => hzm (h.symm ▸ hzg),hme,hzm,hzg,?_⟩
  intro r hr hmr
  exact retained_five_arm_link hc hxy hx hy hz hxw hxz hyz φ γ m hpx hpy e heγ f hfγ hme.symm hmf.symm hzm hr hmr

/-- Two actual low arms on one retained stem cannot both survive
deletion of gamma. Their slot sets would require six of five slots. -/
theorem no_two_retained_low_legs (hc : SevenCritical G) {x y w z t : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxt : x ≠ t) (hyt : y ≠ t) (hzt : z ≠ t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y w) (heγ : φ.colour e ≠ γ)
    (f : (FanRoot G x y).Adj z w) (j : (FanRoot G x y).Adj t w)
    (hfγ : φ.colour f ≠ γ) (hjγ : φ.colour j ≠ γ) : False := by
  classical
  obtain ⟨L,hL,hdata⟩ := retained_five_arm_slots hc hxy hx hy hz hxw hxz hyz φ γ hpx hpy e heγ f hfγ
  obtain ⟨M,hM,hdata'⟩ := retained_five_arm_slots hc hxy hx hy ht hxw hxt hyt φ γ hpx hpy e heγ j hjγ
  have hd : Disjoint L M := by
    apply disjoint_left.mpr
    intro m hm hn
    obtain ⟨hmg,_,hzm,hzg,hZ⟩ := hdata m hm
    obtain ⟨_,_,htm,htg,hT⟩ := hdata' m hn
    obtain ⟨r,hr,hmr,hgr,hrz,hrt⟩ :
        ∃ r : V, (r = x ∨ r = y) ∧ φ.Missing r m ∧ ¬ φ.Missing r γ ∧ r ≠ z ∧ r ≠ t := by
      rcases root_coverage hc hxy hx hy φ γ hpx hpy m hmg with h | h
      · exact ⟨x,.inl rfl,h,hpx,hxz,hxt⟩
      · exact ⟨y,.inr rfl,h,hpy,hyz,hyt⟩
    exact φ.three_kempe_ends_separate hrz hrt hzt
      (NearOrbit.endpoint_of_missing_present φ hmr hgr)
      (NearOrbit.endpoint_of_present_missing φ hzm hzg)
      (NearOrbit.endpoint_of_present_missing φ htm htg)
      (hZ r hr hmr).symm (hT r hr hmr).symm
  let P := ((univ : Finset (Fin 7)).erase γ).erase (φ.colour e)
  have hp : P.card = 5 := by simp [P,heγ]
  have hsub : L ∪ M ⊆ P := by
    intro m hm
    rcases mem_union.mp hm with h | h
    · exact mem_erase.mpr ⟨(hdata m h).2.1,mem_erase.mpr ⟨(hdata m h).1,mem_univ _⟩⟩
    · exact mem_erase.mpr ⟨(hdata' m h).2.1,mem_erase.mpr ⟨(hdata' m h).1,mem_univ _⟩⟩
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hd,hp] at hcard
  omega

end Main7A2.AuditReceiver
#print axioms Main7A2.AuditReceiver.retained_five_arm_link
#print axioms Main7A2.AuditReceiver.retained_five_arm_slots
#print axioms Main7A2.AuditReceiver.no_two_retained_low_legs
