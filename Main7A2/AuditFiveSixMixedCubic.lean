import Main7A2.AuditFiveSixMixedStrongPair
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A common presented colour and disjoint outside missing
sets imply a degree sum of at least seven. -/
theorem common_outside_disjoint_degree_sum (hc : SevenCritical G)
    {x y z t : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (a : Fin 7)
    (hgR : a ∈ commonPresent φ) (haz : ¬ φ.Missing z a) (hat : ¬ φ.Missing t a)
    (hno : ∀ c : Fin 7, c ∉ commonPresent φ → φ.Missing z c → φ.Missing t c → False) :
    7 ≤ G.degree z + G.degree t := by
  classical
  let K := (univ : Finset (Fin 7)) \ commonPresent φ
  let A := φ.retainedMissing univ z
  let B := φ.retainedMissing univ t
  have hR := commonPresent_card hc e φ
  rw [hx,hy] at hR
  have hK : K.card = 5 := by
    dsimp [K]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have hA := φ.degree_add_fanMissing e z
  have hB := φ.degree_add_fanMissing e t
  simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hA
  simp only [hxt.symm,hyt.symm,or_self,ite_false,Nat.add_zero] at hB
  change G.degree z + A.card = 7 at hA
  change G.degree t + B.card = 7 at hB
  have hAsub : A ⊆ K ∪ (commonPresent φ).erase (a) := by
    intro c hc'
    by_cases h : c ∈ commonPresent φ
    · exact mem_union_right _ (mem_erase.mpr ⟨fun he =>
        haz (he ▸ (mem_filter.mp hc').2),h⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  have hBsub : B ⊆ K ∪ (commonPresent φ).erase a := by
    intro c hc'
    by_cases h : c ∈ commonPresent φ
    · exact mem_union_right _ (mem_erase.mpr ⟨fun he =>
        hat (he ▸ (mem_filter.mp hc').2),h⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  let C := (commonPresent φ).erase a
  have hC : C.card = 1 := by
    dsimp [C]
    rw [card_erase_of_mem hgR]
    omega
  have hAc : A ⊆ (A ∩ K) ∪ C := by
    intro c hc'
    rcases mem_union.mp (hAsub hc') with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hc',h⟩)
    · exact mem_union_right _ h
  have hBc : B ⊆ (B ∩ K) ∪ C := by
    intro c hc'
    rcases mem_union.mp (hBsub hc') with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hc',h⟩)
    · exact mem_union_right _ h
  have hdis : Disjoint (A ∩ K) (B ∩ K) := by
    apply disjoint_left.mpr
    intro c ha hb
    exact hno c (mem_sdiff.mp (mem_inter.mp ha).2).2
      (mem_filter.mp (mem_inter.mp ha).1).2 (mem_filter.mp (mem_inter.mp hb).1).2
  have hsub : (A ∩ K) ∪ (B ∩ K) ⊆ K := by
    intro c h
    rcases mem_union.mp h with h | h <;> exact (mem_inter.mp h).2
  have hsum := card_le_card hsub
  rw [card_union_of_disjoint hdis,hK] at hsum
  have ha := card_le_card hAc
  have hb := card_le_card hBc
  have hca := card_union_le (A ∩ K) C
  have hcb := card_union_le (B ∩ K) C
  omega


/-- Two distinct full supports, one retained and the other
matching the retained six leaf's vacancy, cannot both have
cubic arms. The two chains are in one actual colour graph. -/
theorem five_six_mixed_cubic_impossible (hc : SevenCritical G)
    {x y s w u z t : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hs : G.degree s = 6) (hsx : s ≠ x)
    (hxw : x ≠ w) (hxu : x ≠ u) (hsu : s ≠ u) (hws : w ≠ s) (hwu : w ≠ u)
    (hxz : x ≠ z) (hxt : x ≠ t) (hst : s ≠ t) (hyz : y ≠ z) (hyt : y ≠ t)
    (hz : G.degree z = 3) (ht : G.degree t = 3)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (l : (FanRoot G x y).Adj y s) (f : (FanRoot G x y).Adj y w)
    (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hl : φ.colour l ∉ commonPresent φ) (hf : φ.colour f ∉ commonPresent φ)
    (ha : φ.Missing s (φ.colour j)) : False := by
  classical
  obtain ⟨hgR,hgd,_⟩ := five_six_mixed_strong_pair_links hc e hx hy hs hsx hxw hxu hsu hws
    hxz hxt hst hyz hyt (by omega : G.degree z ≤ 4) (by omega : G.degree t ≤ 4)
    φ l f g j d hl hf ha
  have hzt : z ≠ t := by
    intro he
    subst t
    exact φ.proper g.symm d.symm hwu
      ((φ.symmetric g.symm).trans (hgd.trans (φ.symmetric d.symm).symm))
  have h := common_outside_disjoint_degree_sum hc e hx hy hxz hxt hyz hyt φ
    (φ.colour g) hgR (fun h => h g.symm (φ.symmetric g.symm))
    (fun h => h d.symm ((φ.symmetric d.symm).trans hgd.symm)) (fun c hc' hcz hct =>
      five_six_mixed_strong_pair_no_shared_outside hc e hx hy hs hsx hxw hxu hsu hws
        hxz hxt hst hyz hyt hzt (by omega : G.degree z ≤ 4) (by omega : G.degree t ≤ 4)
        φ l f g j d hl hf ha hc' hcz hct)
  omega

/-- Migration along a retained six stem also transfers the
ordinary-support payment criterion to the stem of its vacancy. -/
theorem five_six_migrated_ordinary_payment (hc : SevenCritical G)
    {x y s u : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hs : G.degree s = 6) (hsx : s ≠ x) (hu : G.degree u = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (l : (FanRoot G x y).Adj y s) (j : (FanRoot G x y).Adj y u)
    (hl : φ.colour l ∉ commonPresent φ) (ha : φ.Missing s (φ.colour j))
    (hnC : u ∉ clmzC G) (hcount : 3 ≤ (fullNeighbours G y).card) :
    (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ) ≤
      clmzCharge G y := by
  classical
  have hus : u ≠ s := by intro h; rw [h,hs] at hu; omega
  have hrev : FanRoot G x y = FanRoot G y x := by
    simp only [FanRoot,Sym2.eq_swap (a := x) (b := y)]
  let ρ : ProperEdgeColouring (FanRoot G y x) 7 := φ.restrict (le_of_eq hrev.symm)
  have f : (FanRoot G y x).Adj y s := hrev ▸ l
  have g : (FanRoot G y x).Adj y u := hrev ▸ j
  have hf : ρ.colour f = φ.colour l := rfl
  have hg : ρ.colour g = φ.colour j := rfl
  have hkx : φ.Missing x (φ.colour l) := by
    by_contra hn
    exact hl (mem_filter.mpr ⟨mem_univ _,hn,fun h => h l rfl⟩)
  have hρx : ρ.Missing x (ρ.colour f) := by
    intro v ed he
    exact hkx ((le_of_eq hrev.symm) ed) (he.trans hf)
  have hρs : ρ.Missing s (ρ.colour g) := by
    intro v ed he
    exact ha ((le_of_eq hrev.symm) ed) (he.trans hg)
  obtain ⟨ψ,_,hfill,hkeep⟩ := AuditMigration.migrate_two_spokes ρ e.symm f g hus hρx hρs
  have ex : (FanRoot G y s).Adj y x := fanRoot_spoke_iff.mpr ⟨e.symm,hsx.symm⟩
  have eu : (FanRoot G y s).Adj y u := fanRoot_spoke_iff.mpr ⟨(fanRoot_adj_iff.mp g).1,hus⟩
  have hrev' : FanRoot G y s = FanRoot G s y := by
    simp only [FanRoot,Sym2.eq_swap (a := y) (b := s)]
  let χ : ProperEdgeColouring (FanRoot G s y) 7 := ψ.restrict (le_of_eq hrev'.symm)
  have ex' : (FanRoot G s y).Adj y x := hrev' ▸ ex
  have eu' : (FanRoot G s y).Adj y u := hrev' ▸ eu
  have hx' : χ.Missing s (χ.colour ex') := by
    intro v ed he
    exact hfill ex ((le_of_eq hrev'.symm) ed) he
  have hu' : χ.Missing s (χ.colour eu') := by
    intro v ed he
    exact hkeep eu ((le_of_eq hrev'.symm) ed) he
  exact five_six_one_retained_ordinary_payment hc (fanRoot_adj_iff.mp l).1.symm hs hy
    hu hx hsx.symm χ eu' ex' (fun h => (mem_filter.mp h).2.1 hu')
    (fun h => (mem_filter.mp h).2.1 hx') hnC hcount

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.common_outside_disjoint_degree_sum
#print axioms Main7A2.AuditSpecial.five_six_mixed_cubic_impossible
#print axioms Main7A2.AuditSpecial.five_six_migrated_ordinary_payment
