import Main7A2.R39CQuarticSaturatedAllPrivate
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The near-tight root oriented toward the SIX endpoint. -/
structure SixFourRoot (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) where
  edge : G.Adj x y
  dx : G.degree x = 4
  dy : G.degree y = 6

namespace SixFourRoot
variable {x y : V} (R : SixFourRoot G x y)
include R


theorem common_singleton (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    ∃ c : Fin 7, commonPresent φ = {c} :=
  AuditGeneralPalette.near_common_unique hc.no_seven_colour R.edge (by rw [R.dx,R.dy]) φ

theorem retained_leg (hc : SevenCritical G)
    {w z : V} (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hz : G.degree z ≤ 5) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c : Fin 7} (hcR : c ∈ commonPresent φ)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ≠ c) : φ.colour g = c :=
  AuditGeneralPalette.near_tight_low_arm hc.no_seven_colour R.edge
    (by rw [R.dx,R.dy]) (by rw [R.dx]; decide) (by rw [R.dy]; decide)
    (by omega) hxw hxz hyz φ c (mem_filter.mp hcR).2.1 (mem_filter.mp hcR).2.2 f g hf

theorem retained_six_missing (hc : SevenCritical G)
    {s : V} (hs : G.degree s = 6) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c : Fin 7} (hcR : c ∈ commonPresent φ)
    (l : (FanRoot G x y).Adj y s) (hl : φ.colour l ≠ c) :
    φ.Missing s c := by
  classical
  let K := (univ : Finset (Fin 7)).erase c
  let H := φ.rootedRetention K
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sy,fy⟩ :=
    AuditGeneralPalette.near_tight_kernel hc.no_seven_colour R.edge
      (by rw [R.dx,R.dy]) (by rw [R.dx]; decide) (by rw [R.dy]; decide)
      φ c (mem_filter.mp hcR).2.1 (mem_filter.mp hcR).2.2
  have hls : H.Adj y s := .inl ⟨l,mem_erase.mpr ⟨hl,mem_univ _⟩⟩
  have hsF := fy s hls hsx
  have hle : F.degree s ≤ H.degree s := SimpleGraph.degree_le_of_le hFH
  have hcount := φ.degree_rootedRetention_add_missing K R.edge s
  simp only [hsx,l.ne.symm,or_self,ite_false,Nat.add_zero] at hcount
  have hk : K.card = 6 := by simp [K]
  have hsM : (φ.retainedMissing K s).card = 0 := by
    change H.degree s + (φ.retainedMissing K s).card = K.card at hcount
    omega
  obtain ⟨a,ha⟩ := six_missing_singleton R.edge hs hsx l.ne.symm φ
  have ham : φ.Missing s a := by
    have h : a ∈ φ.retainedMissing univ s := by rw [ha]; simp
    exact (mem_filter.mp h).2
  have he : a = c := by
    by_contra hn
    have hm : a ∈ φ.retainedMissing K s :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨hn,mem_univ _⟩,ham⟩
    have hp := card_pos.mpr (show (φ.retainedMissing K s).Nonempty from ⟨a,hm⟩)
    omega
  exact he ▸ ham

/-- Every retained low leg belongs to the root component for every
missing colour at the six-side. -/
theorem retained_leg_link (hc : SevenCritical G)
    {w z : V} (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hz : G.degree z ≤ 5) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c p : Fin 7} (hcR : c ∈ commonPresent φ) (hp : φ.Missing y p)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ≠ c) : (φ.twoColour p c).Reachable z y := by
  classical
  by_contra hsep
  have hg := R.retained_leg hc hxw hxz hyz hz φ hcR f g hf
  let ψ := φ.kempeSwap p c z
  have hR := common_outside_swap_preserve hc R.edge φ hcR (.inr rfl) hp hsep
  have hf' : ψ.colour f ≠ c := by
    rw [φ.kempeSwap_colour_of_not_reachable p c f hsep]
    exact hf
  have hzw : (φ.twoColour p c).Reachable z w :=
    (show (φ.twoColour p c).Adj z w from ⟨g.symm,.inr ((φ.symmetric g.symm).trans hg)⟩).reachable
  have hg' : ψ.colour g = p := by
    rw [φ.kempeSwap_colour_of_reachable p c g hzw,hg,Equiv.swap_apply_right]
  have h := R.retained_leg hc hxw hxz hyz hz ψ (hR.symm ▸ hcR) f g hf'
  exact (mem_filter.mp hcR).2.2 (hg'.symm.trans h ▸ hp)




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




/-- Two distinct retained low-arm endpoints cannot share a
six-side vacancy in the unique common-colour component. -/
theorem retained_pair_no_shared_y (hc : SevenCritical G)
    {w u z t : V} (hxw : x ≠ w) (hxu : x ≠ u)
    (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c p : Fin 7}
    (hcR : c ∈ commonPresent φ) (hp : φ.Missing y p)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hf : φ.colour f ≠ c) (hj : φ.colour j ≠ c)
    (hpz : φ.Missing z p) (hpt : φ.Missing t p) : False := by
  classical
  have hg := R.retained_leg hc hxw hxz hyz hz φ hcR f g hf
  have hd := R.retained_leg hc hxu hxt hyt ht φ hcR j d hj
  have hzL := R.retained_leg_link hc hxw hxz hyz hz φ hcR hp f g hf
  have htL := R.retained_leg_link hc hxu hxt hyt ht φ hcR hp j d hj
  exact φ.three_kempe_ends_separate hyz hyt hzt
    (NearOrbit.endpoint_of_missing_present φ hp (mem_filter.mp hcR).2.2)
    (NearOrbit.endpoint_of_missing_present φ hpz (fun h => h g.symm ((φ.symmetric g.symm).trans hg)))
    (NearOrbit.endpoint_of_missing_present φ hpt (fun h => h d.symm ((φ.symmetric d.symm).trans hd)))
    hzL.symm htL.symm

/-- Both physical remote endpoints of two retained low arms
have disjoint missing sets in the original seven-colour table. -/
theorem retained_pair_no_shared_missing (hc : SevenCritical G)
    {w u z t : V} (hxw : x ≠ w) (hxu : x ≠ u)
    (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c m : Fin 7}
    (hcR : c ∈ commonPresent φ)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hf : φ.colour f ≠ c) (hj : φ.colour j ≠ c)
    (hmz : φ.Missing z m) (hmt : φ.Missing t m) : False := by
  classical
  have hg := R.retained_leg hc hxw hxz hyz hz φ hcR f g hf
  have hmc : m ≠ c := fun h => hmz g.symm ((φ.symmetric g.symm).trans (hg.trans h.symm))
  rcases R.coverage hc φ hcR hmc with hmx | hmy
  · have hycount := φ.degree_add_fanMissing R.edge y
    simp only [R.dy,or_true,ite_true] at hycount
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
    have hpy := (mem_filter.mp hp).2
    have hroot := φ.reachable_missing_of_uncolourable hc.no_seven_colour m p hmx hpy
    obtain ⟨hsz,_⟩ := five_six_exterior_outside_swap hc R.edge φ hxz.symm hyz.symm hmx hpy (.inl hmz)
    obtain ⟨hst,_⟩ := five_six_exterior_outside_swap hc R.edge φ hxt.symm hyt.symm hmx hpy (.inl hmt)
    let ψ := φ.kempeSwap m p x
    have hmout : m ∉ commonPresent φ := fun h => (mem_filter.mp h).2.1 hmx
    have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
    obtain ⟨a,ha⟩ := R.common_singleton hc φ
    have he : a = c := (show c = a by simpa [ha] using hcR).symm
    have hpal : commonPresent φ = {c} := by rw [ha,he]
    have hfout : φ.colour f ∉ commonPresent φ := by simpa [hpal] using hf
    have hjout : φ.colour j ∉ commonPresent φ := by simpa [hpal] using hj
    have hR := common_palette_swap_outside hc R.edge φ x hmout hpout
    have hf' : ψ.colour f ≠ c := fun h =>
      (outside_swap_keeps_outside hc R.edge φ x hmout hpout f hfout) (h.symm ▸ (hR.symm ▸ hcR))
    have hj' : ψ.colour j ≠ c := fun h =>
      (outside_swap_keeps_outside hc R.edge φ x hmout hpout j hjout) (h.symm ▸ (hR.symm ▸ hcR))
    have hmy' : ψ.Missing y m :=
      (φ.missing_kempeSwap m p m x y hroot).2 (by rw [Equiv.swap_apply_left]; exact hpy)
    have hmz' : ψ.Missing z m :=
      (φ.missing_kempeSwap_of_not_reachable m p m x z (fun h => hsz h.symm)).2 hmz
    have hmt' : ψ.Missing t m :=
      (φ.missing_kempeSwap_of_not_reachable m p m x t (fun h => hst h.symm)).2 hmt
    exact R.retained_pair_no_shared_y hc hxw hxu hxz hxt hyz hyt hzt hz ht ψ (hR.symm ▸ hcR)
      hmy' f g j d hf' hj' hmz' hmt'
  · exact R.retained_pair_no_shared_y hc hxw hxu hxz hxt hyz hyt hzt hz ht φ hcR hmy f g j d hf hj hmz hmt


end SixFourRoot
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.SixFourRoot.retained_leg
#print axioms Main7A2.AuditSpecial.SixFourRoot.retained_leaf_no_low_leg
#print axioms Main7A2.AuditSpecial.SixFourRoot.retained_pair_no_shared_missing
