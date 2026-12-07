import Main7A2.AuditR101TwoStrongCommonBudget
open Main7 Finset Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.TwoStrongCommonRoot
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y h q : V} (R : TwoStrongCommonRoot G x y h q)
include R

theorem six_lock (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y q) (hf : φ.colour f ∈ commonPresent φ)
    {c m : Fin 7} (hcR : c ∈ commonPresent φ) (hhc : φ.Missing h c)
    (hmy : φ.Missing y m) :
    (φ.twoColour m c).Reachable h y := by
  classical
  by_contra hn
  let ψ := φ.kempeSwap m c h
  have hR := common_outside_swap_preserve hc R.edge φ hcR (.inr rfl) hmy hn
  have hhm : ψ.Missing h m :=
    (φ.missing_kempeSwap m c m h h SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hhc)
  have hf' : ψ.colour f ∈ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable m c f hn]
    exact hf
  obtain ⟨d,hd,hdh⟩ := (R.saturated hc ψ f hf').2.1
  obtain ⟨a,ha⟩ := six_missing_singleton R.edge R.dh R.hx R.eh.ne.symm ψ
  have hm : m ∈ ψ.retainedMissing univ h := mem_filter.mpr ⟨mem_univ _,hhm⟩
  have hd' : d ∈ ψ.retainedMissing univ h := mem_filter.mpr ⟨mem_univ _,hdh⟩
  rw [ha,mem_singleton] at hm hd'
  rw [hR,hd'.trans hm.symm] at hd
  exact (mem_filter.mp hd).2.2 hmy

theorem arm_lock (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y q) (hf : φ.colour f ∈ commonPresent φ)
    {w z : V} (ew : G.Adj y w) (hwx : w ≠ x) (hwh : w ≠ h) (hwq : w ≠ q)
    (hzx : z ≠ x) (hzy : z ≠ y) (hz : G.degree z ≤ 4)
    (g : (FanRoot G x y).Adj w z) {m : Fin 7} (hmy : φ.Missing y m) :
    (φ.twoColour m (φ.colour g)).Reachable z y := by
  classical
  by_contra hn
  let c := φ.colour g
  have hcR := (R.saturated hc φ f hf).1 w ew hwx hwh hwq z hzx hzy hz g
  let ψ := φ.kempeSwap m c z
  have hR := common_outside_swap_preserve hc R.edge φ hcR (.inr rfl) hmy hn
  have hg : ψ.colour g = m := by
    rw [ψ.symmetric g,φ.kempeSwap_colour_of_reachable _ _ g.symm SimpleGraph.Reachable.rfl,
      φ.symmetric g.symm]
    exact Equiv.swap_apply_right m c
  have hf' : ψ.colour f ∈ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable m c f hn]
    exact hf
  have hnew := (R.saturated hc ψ f hf').1 w ew hwx hwh hwq z hzx hzy hz g
  rw [hR,hg] at hnew
  exact (mem_filter.mp hnew).2.2 hmy

theorem forbidden_shared_vacancy (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y q) (hf : φ.colour f ∈ commonPresent φ)
    {c m : Fin 7} (hcR : c ∈ commonPresent φ) (hhc : φ.Missing h c)
    {w z : V} (ew : G.Adj y w) (hwx : w ≠ x) (hwh : w ≠ h) (hwq : w ≠ q)
    (hzx : z ≠ x) (hzy : z ≠ y) (hz : G.degree z ≤ 4)
    (g : (FanRoot G x y).Adj w z) (hg : φ.colour g = c)
    (hmy : φ.Missing y m) (hmz : φ.Missing z m) : False := by
  classical
  have hcm : c ≠ m := fun he => (mem_filter.mp hcR).2.2 (he.symm ▸ hmy)
  have hhm : ¬ φ.Missing h m := by
    intro hm
    obtain ⟨a,ha⟩ := six_missing_singleton R.edge R.dh R.hx R.eh.ne.symm φ
    have h1 : c ∈ φ.retainedMissing univ h := mem_filter.mpr ⟨mem_univ _,hhc⟩
    have h2 : m ∈ φ.retainedMissing univ h := mem_filter.mpr ⟨mem_univ _,hm⟩
    rw [ha,mem_singleton] at h1 h2
    exact hcm (h1.trans h2.symm)
  have hzc : ¬ φ.Missing z c := fun hm => hm g.symm ((φ.symmetric g.symm).trans hg)
  have hhz : h ≠ z := by
    intro he
    have hd := R.dh
    rw [he] at hd
    omega
  have h1 := R.six_lock hc φ f hf hcR hhc hmy
  have h2 := R.arm_lock hc φ f hf ew hwx hwh hwq hzx hzy hz g hmy
  rw [hg] at h2
  exact φ.three_kempe_ends_separate R.eh.ne hzy.symm hhz
    (NearOrbit.endpoint_of_missing_present φ hmy (mem_filter.mp hcR).2.2)
    (NearOrbit.endpoint_of_present_missing φ hhm hhc)
    (NearOrbit.endpoint_of_missing_present φ hmz hzc) h1.symm h2.symm

/-- A strong arm cannot use the common colour missing at the six leaf
when the third full stem is common-coloured. -/
theorem arm_not_six_missing (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y q) (hf : φ.colour f ∈ commonPresent φ)
    {c : Fin 7} (hcR : c ∈ commonPresent φ) (hhc : φ.Missing h c)
    {w z : V} (ew : G.Adj y w) (hwx : w ≠ x) (hwh : w ≠ h) (hwq : w ≠ q)
    (hzx : z ≠ x) (hzy : z ≠ y) (hz : G.degree z ≤ 4)
    (g : (FanRoot G x y).Adj w z) : φ.colour g ≠ c := by
  classical
  intro hg
  by_cases hex : ∃ m, φ.Missing y m ∧ φ.Missing z m
  · obtain ⟨m,hm,hmz⟩ := hex
    exact R.forbidden_shared_vacancy hc φ f hf hcR hhc ew hwx hwh hwq hzx hzy hz g hg hm hmz
  have hn : ∃ n, φ.Missing x n ∧ φ.Missing z n := by
    by_contra hnone
    have hsub : φ.retainedMissing univ z ⊆ (commonPresent φ).erase c := by
      intro d hd
      have hm := (mem_filter.mp hd).2
      refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,fun hx => hnone ⟨d,hx,hm⟩,
        fun hy => hex ⟨d,hy,hm⟩⟩⟩
      intro he
      exact hm g.symm ((φ.symmetric g.symm).trans (hg.trans he.symm))
    have hcnt := φ.degree_add_fanMissing R.edge z
    simp only [hzx,hzy,or_self,ite_false,Nat.add_zero] at hcnt
    have hcard := commonPresent_card hc R.edge φ
    rw [R.dx,R.dy] at hcard
    have hh := card_le_card hsub
    rw [card_erase_of_mem hcR] at hh
    omega
  obtain ⟨n,hnx,hnz⟩ := hn
  have hcnt := φ.degree_add_fanMissing R.edge y
  simp only [R.dy,or_true,ite_true] at hcnt
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  have hmy := (mem_filter.mp hm).2
  have hnc : n ≠ c := fun he => (mem_filter.mp hcR).2.1 (he ▸ hnx)
  have hmc : m ≠ c := fun he => (mem_filter.mp hcR).2.2 (he ▸ hmy)
  obtain ⟨_,hsep⟩ := five_six_exterior_outside_swap hc R.edge φ hzx hzy hnx hmy (.inl hnz)
  let ψ := φ.kempeSwap n m z
  have hc' : c ∈ commonPresent ψ := by
    rw [common_palette_swap_outside hc R.edge φ z
      (fun h => (mem_filter.mp h).2.1 hnx) (fun h => (mem_filter.mp h).2.2 hmy)]
    exact hcR
  have hh' : ψ.Missing h c := missing_swap_fixed_colour φ n m c z h hnc.symm hmc.symm hhc
  have hy' : ψ.Missing y m :=
    (φ.missing_kempeSwap_of_not_reachable n m m z y hsep).2 hmy
  have hz' : ψ.Missing z m :=
    (φ.missing_kempeSwap n m m z z SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hnz)
  have hg' : ψ.colour g = c := by
    rw [ψ.symmetric g,φ.kempeSwap_colour_of_reachable _ _ g.symm SimpleGraph.Reachable.rfl,
      φ.symmetric g.symm,hg,Equiv.swap_apply_of_ne_of_ne hnc.symm hmc.symm]
  have hf' : ψ.colour f ∈ commonPresent ψ := by
    rw [φ.kempeSwap_colour_of_not_reachable n m f hsep,
      common_palette_swap_outside hc R.edge φ z
        (fun h => (mem_filter.mp h).2.1 hnx) (fun h => (mem_filter.mp h).2.2 hmy)]
    exact hf
  exact R.forbidden_shared_vacancy hc ψ f hf' hc' hh' ew hwx hwh hwq hzx hzy hz g hg' hy' hz'

end Main7A2.AuditSpecial.TwoStrongCommonRoot
#print axioms Main7A2.AuditSpecial.TwoStrongCommonRoot.six_lock
#print axioms Main7A2.AuditSpecial.TwoStrongCommonRoot.arm_lock
#print axioms Main7A2.AuditSpecial.TwoStrongCommonRoot.forbidden_shared_vacancy
#print axioms Main7A2.AuditSpecial.TwoStrongCommonRoot.arm_not_six_missing
