import Main7A2.AuditFourSixProjection
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace FourSixRoot
variable {x y : V} (R : FourSixRoot G x y)
include R

theorem coverage (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c : Fin 7} (hcR : c ∈ commonPresent φ) {m : Fin 7} (hm : m ≠ c) :
    φ.Missing x m ∨ φ.Missing y m := by
  classical
  obtain ⟨a,ha⟩ := R.common_singleton hc φ
  have he : c = a := by simpa [ha] using hcR
  by_contra h
  push Not at h
  have hmR : m ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,h.1,h.2⟩
  rw [ha,mem_singleton] at hmR
  exact hm (hmR.trans he.symm)

theorem retained_leaf_link (hc : SevenCritical G)
    {s : V} (hs : G.degree s = 6) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c p : Fin 7}
    (hcR : c ∈ commonPresent φ) (hp : φ.Missing y p)
    (l : (FanRoot G x y).Adj y s) (hl : φ.colour l ≠ c) :
    (φ.twoColour p c).Reachable s y := by
  classical
  by_contra hsep
  have hsc := R.retained_six_missing hc hs hsx φ hcR l hl
  let ψ := φ.kempeSwap p c s
  have hR := common_outside_swap_preserve hc R.edge φ hcR (.inr rfl) hp hsep
  have hl' : ψ.colour l ≠ c := by
    rw [φ.kempeSwap_colour_of_not_reachable p c l hsep]; exact hl
  have hsp : ψ.Missing s p :=
    (φ.missing_kempeSwap p c p s s SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hsc)
  have hsc' := R.retained_six_missing hc hs hsx ψ (hR.symm ▸ hcR) l hl'
  have hcount := ψ.degree_add_fanMissing R.edge s
  simp only [hs,hsx,l.ne.symm,or_self,ite_false,Nat.add_zero] at hcount
  have hsub : ({p,c} : Finset (Fin 7)) ⊆ ψ.retainedMissing univ s := by
    intro m hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl | rfl
    · simp [retainedMissing,hsp]
    · simp [retainedMissing,hsc']
  have h := card_le_card hsub
  have hpc : p ≠ c := fun he => (mem_filter.mp hcR).2.2 (he ▸ hp)
  rw [card_pair hpc] at h
  omega

theorem retained_leaf_no_y_vacancy (hc : SevenCritical G)
    {s w z : V} (hs : G.degree s = 6) (hsx : s ≠ x)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hz : G.degree z ≤ 5) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c p : Fin 7} (hcR : c ∈ commonPresent φ) (hp : φ.Missing y p)
    (l : (FanRoot G x y).Adj y s) (hl : φ.colour l ≠ c)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ≠ c) (hpz : φ.Missing z p) : False := by
  classical
  have hsc := R.retained_six_missing hc hs hsx φ hcR l hl
  have hsp : ¬ φ.Missing s p := by
    obtain ⟨a,ha⟩ := six_missing_singleton R.edge hs hsx l.ne.symm φ
    have h1 : c ∈ φ.retainedMissing univ s := mem_filter.mpr ⟨mem_univ _,hsc⟩
    have h2 : p ∈ φ.retainedMissing univ s → False := by
      intro h
      rw [ha,mem_singleton] at h1 h
      exact (mem_filter.mp hcR).2.2 ((h.trans h1.symm) ▸ hp)
    exact fun h => h2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hsL := R.retained_leaf_link hc hs hsx φ hcR hp l hl
  have hzL := R.retained_leg_link hc hxw hxz hyz hz φ hcR hp f g hf
  have hg := R.retained_leg hc hxw hxz hyz hz φ hcR f g hf
  have hsz : s ≠ z := by intro h; rw [h] at hs; omega
  exact φ.three_kempe_ends_separate l.ne hyz hsz
    (NearOrbit.endpoint_of_missing_present φ hp (mem_filter.mp hcR).2.2)
    (NearOrbit.endpoint_of_present_missing φ hsp hsc)
    (NearOrbit.endpoint_of_missing_present φ hpz (fun h => h g.symm ((φ.symmetric g.symm).trans hg)))
    hsL.symm hzL.symm

/-- With a retained second six leaf no retained low arm exists. -/
theorem retained_leaf_no_low_leg (hc : SevenCritical G)
    {s w z : V} (hs : G.degree s = 6) (hsx : s ≠ x)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hz : G.degree z ≤ 5) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c : Fin 7} (hcR : c ∈ commonPresent φ)
    (l : (FanRoot G x y).Adj y s) (hl : φ.colour l ≠ c)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ≠ c) : False := by
  classical
  have hg := R.retained_leg hc hxw hxz hyz hz φ hcR f g hf
  have hcount := φ.degree_add_fanMissing R.edge z
  simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hcount
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ z).card by omega)
  have hmz := (mem_filter.mp hm).2
  have hmc : m ≠ c := fun h => hmz g.symm ((φ.symmetric g.symm).trans (hg.trans h.symm))
  rcases R.coverage hc φ hcR hmc with hmx | hmy
  · have hycount := φ.degree_add_fanMissing R.edge y
    simp only [R.dy,or_true,ite_true] at hycount
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
    have hpy := (mem_filter.mp hp).2
    obtain ⟨_,hsep⟩ := five_six_exterior_outside_swap hc R.edge φ hxz.symm hyz.symm hmx hpy (.inl hmz)
    let ψ := φ.kempeSwap m p z
    have hmout : m ∉ commonPresent φ := fun h => (mem_filter.mp h).2.1 hmx
    have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
    have hR := common_palette_swap_outside hc R.edge φ z hmout hpout
    have hf' : ψ.colour f ≠ c := by rw [φ.kempeSwap_colour_of_not_reachable m p f hsep]; exact hf
    have hl' : ψ.colour l ≠ c := by rw [φ.kempeSwap_colour_of_not_reachable m p l hsep]; exact hl
    have hpy' := (φ.missing_kempeSwap_of_not_reachable m p p z y hsep).2 hpy
    have hpz' : ψ.Missing z p :=
      (φ.missing_kempeSwap m p p z z SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_right]; exact hmz)
    exact R.retained_leaf_no_y_vacancy hc hs hsx hxw hxz hyz hz ψ (hR.symm ▸ hcR) hpy' l hl' f g hf' hpz'
  · exact R.retained_leaf_no_y_vacancy hc hs hsx hxw hxz hyz hz φ hcR hmy l hl f g hf hmz

/-- If the second six leaf has the unique common stem, a retained
low leg would force it to present every outside colour. -/
theorem common_leaf_no_low_leg (hc : SevenCritical G)
    {s w z : V} (hs : G.degree s = 6) (hsx : s ≠ x)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hz : G.degree z ≤ 5) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c : Fin 7} (hcR : c ∈ commonPresent φ)
    (l : (FanRoot G x y).Adj y s) (hl : φ.colour l = c)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ≠ c) : False := by
  classical
  have hzs : z ≠ s := by intro h; rw [h,hs] at hz; omega
  have no_y (ρ : ProperEdgeColouring (FanRoot G x y) 7) (hc' : c ∈ commonPresent ρ)
      (hl' : ρ.colour l = c) (hf' : ρ.colour f ≠ c)
      {p : Fin 7} (hp : ρ.Missing y p) (hps : ρ.Missing s p) : False := by
    have hsep := single_edge_component_separate ρ l hp hps hyz.symm hzs
    rw [hl'] at hsep
    exact hsep (R.retained_leg_link hc hxw hxz hyz hz ρ hc' hp f g hf')
  obtain ⟨m,hm⟩ := six_missing_singleton R.edge hs hsx l.ne.symm φ
  have hms : φ.Missing s m := by
    have h : m ∈ φ.retainedMissing univ s := by rw [hm]; simp
    exact (mem_filter.mp h).2
  have hmc : m ≠ c := fun h => hms l.symm ((φ.symmetric l.symm).trans (hl.trans h.symm))
  rcases R.coverage hc φ hcR hmc with hmx | hmy
  · have hycount := φ.degree_add_fanMissing R.edge y
    simp only [R.dy,or_true,ite_true] at hycount
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
    have hpy := (mem_filter.mp hp).2
    obtain ⟨_,hsep⟩ := five_six_exterior_outside_swap hc R.edge φ hsx l.ne.symm hmx hpy (.inl hms)
    let ψ := φ.kempeSwap m p s
    have hmout : m ∉ commonPresent φ := fun h => (mem_filter.mp h).2.1 hmx
    have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
    have hR := common_palette_swap_outside hc R.edge φ s hmout hpout
    have hf' : ψ.colour f ≠ c := by rw [φ.kempeSwap_colour_of_not_reachable m p f hsep]; exact hf
    have hl' : ψ.colour l = c := by rw [φ.kempeSwap_colour_of_not_reachable m p l hsep]; exact hl
    have hpy' := (φ.missing_kempeSwap_of_not_reachable m p p s y hsep).2 hpy
    have hps' : ψ.Missing s p :=
      (φ.missing_kempeSwap m p p s s SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_right]; exact hms)
    exact no_y ψ (hR.symm ▸ hcR) hl' hf' hpy' hps'
  · exact no_y φ hcR hl hf hmy hms

/-- Any retained support at a four-side with a second six leaf
is private, regardless of the six leaf's stem colour. -/
theorem two_six_retained_private (hc : SevenCritical G)
    {s w : V} (hs : G.degree s = 6) (hsx : s ≠ x) (hxw : x ≠ w)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c : Fin 7} (hcR : c ∈ commonPresent φ)
    (l : (FanRoot G x y).Adj y s) (f : (FanRoot G x y).Adj y w)
    (hf : φ.colour f ≠ c) : lowHits G w = {y} := by
  classical
  ext z
  rw [mem_singleton]
  constructor
  · intro hz
    obtain ⟨ewz,hz5⟩ := (mem_lowHits G w z).1 hz
    by_contra hzy
    have hxz : x ≠ z := by intro h; rw [← h,R.dx] at hz5; omega
    have g := fanRoot_adj_of_ne ewz hxw.symm f.ne.symm
    by_cases hl : φ.colour l = c
    · exact R.common_leaf_no_low_leg hc hs hsx hxw hxz (Ne.symm hzy) hz5 φ hcR l hl f g hf
    · exact R.retained_leaf_no_low_leg hc hs hsx hxw hxz (Ne.symm hzy) hz5 φ hcR l hl f g hf
  · intro h
    subst z
    exact (mem_lowHits G w y).2 ⟨(fanRoot_adj_iff.mp f).1.symm,by rw [R.dy]; decide⟩

end FourSixRoot
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.FourSixRoot.coverage
#print axioms Main7A2.AuditSpecial.FourSixRoot.retained_leaf_link
#print axioms Main7A2.AuditSpecial.FourSixRoot.retained_leaf_no_y_vacancy
#print axioms Main7A2.AuditSpecial.FourSixRoot.retained_leaf_no_low_leg
#print axioms Main7A2.AuditSpecial.FourSixRoot.common_leaf_no_low_leg
#print axioms Main7A2.AuditSpecial.FourSixRoot.two_six_retained_private
