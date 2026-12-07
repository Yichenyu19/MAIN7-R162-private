import Main7A2.R65CFiveOwnerEquality
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Equality at an adjacent endpoint makes all its three full
supports pure two-owner rows. No further discharging input. -/
theorem r65c_half_pair_pure (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (hgood : NearGoodFiveFive G)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hcharge : clmzCharge G y = 1/2) :
    (fullNeighbours G y).card = 3 ∧
      ∀ w ∈ fullNeighbours G y, lowHits G w = {x,y} := by
  classical
  let F := fullNeighbours G y
  let B := GoodPairSlots G x y
  let A := GoodFiveSlots G y
  let M := MidFiveSlots G y
  let P := PNeighbours G y
  have hBF : B ⊆ F := filter_subset _ _
  have hB := hgood x y e hx hy
  change 3 ≤ B.card at hB
  have hF := card_le_card hBF
  have hC := r67_C_empty_low_excess hc hS
  have hBA : B ⊆ A := by
    intro w hw
    obtain ⟨hwF,hsub⟩ := mem_filter.mp hw
    have h := card_le_card hsub
    rw [card_pair e.ne] at h
    exact mem_filter.mpr ⟨hwF,h,by simp [hC]⟩
  have hA := card_le_card hBA
  have hF3 : 3 ≤ F.card := by omega
  have hA3 : 3 ≤ A.card := by omega
  have hI := r43c_ordinary_five_identity hc hS hy (fun v _ h => by have := hmin v; omega)
  change clmzCharge G y = -1+(F.card:ℚ)/4+(A.card:ℚ)/4+(M.card:ℚ)/12+(P.card:ℚ)/2 at hI
  rw [hcharge] at hI
  have hnatQ : 3*(F.card:ℚ)+3*(A.card:ℚ)+M.card+6*P.card=18 := by linarith
  have hnat : 3*F.card+3*A.card+M.card+6*P.card=18 := by exact_mod_cast hnatQ
  have hF' : F.card = 3 := by omega
  have hP : P.card = 0 := by omega
  have hBF' : B = F := eq_of_subset_of_card_le hBF (by omega)
  refine ⟨hF',?_⟩
  intro w hw
  have hwB : w ∈ B := hBF'.symm ▸ hw
  have hsub : lowHits G w ⊆ ({x,y}:Finset V) := (mem_filter.mp (show w ∈ GoodPairSlots G x y from hwB)).2
  obtain ⟨ew,hw7⟩ := (mem_fullNeighbours G y w).1 hw
  have hmy : y ∈ lowHits G w := (mem_lowHits G w y).2 ⟨ew.symm,by omega⟩
  have hmx : x ∈ lowHits G w := by
    by_contra hn
    have he : lowHits G w = {y} := by
      ext u
      constructor
      · intro hu
        have hh := hsub hu
        simp only [mem_insert,mem_singleton] at hh ⊢
        exact hh.resolve_left (fun h => hn (h ▸ hu))
      · intro hu
        rw [mem_singleton] at hu
        subst u
        exact hmy
    have hPmem : w ∈ P := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw7,y,hy,he⟩,ew⟩
    rw [card_eq_zero.mp hP] at hPmem
    simp at hPmem
  exact subset_antisymm hsub (by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact hmx
    · rw [mem_singleton] at hu
      rwa [hu])

/-- An independent owner with exact third-unit charge and no
saturated supports has precisely one of the manuscript's two
signatures. This uses the verified exact charge identity, not
an extra instance of CLMZ 2.12. -/
theorem r65c_third_owner_signature (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v)
    {y : V} (hy : G.degree y = 5)
    (hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5)
    (hns : ∀ w ∈ fullNeighbours G y, (lowHits G w).card ≤ 3)
    (hcharge : clmzCharge G y = 1/3) :
    let f := (fullNeighbours G y).card
    let g := (GoodFiveSlots G y).card
    let m := (MidFiveSlots G y).card
    let p := (PNeighbours G y).card
    (f = 4 ∧ g = 0 ∧ m = 4 ∧ p = 0) ∨
      (f = 3 ∧ g = 2 ∧ m = 1 ∧ p = 0) := by
  classical
  dsimp only
  let F := fullNeighbours G y
  let A := GoodFiveSlots G y
  let M := MidFiveSlots G y
  let P := PNeighbours G y
  have hn4 (v : V) (_ : G.Adj y v) : G.degree v ≠ 4 := by have := hmin v; omega
  have hC := r67_C_empty_low_excess hc hS
  have hl := r68_independent_five_charge_levels hc hC hy hn4 hn5
  dsimp only at hl
  have hf : F.card = 3 ∨ F.card = 4 := by
    rcases hl with h | h | h
    · have hh := r59c_all_full_no_saturation_margin hc hS hy h.1 hns hn4
      linarith
    · exact h.1
    · linarith [h.2]
  have hp := r65_nonsaturated_card hc hy (by change F.card < 5; omega)
  rw [r68_C_neighbours_empty hC y,card_empty] at hp
  change 0+A.card+M.card=F.card at hp
  have hI := r43c_ordinary_five_identity hc hS hy hn4
  change clmzCharge G y = -1+(F.card:ℚ)/4+(A.card:ℚ)/4+(M.card:ℚ)/12+(P.card:ℚ)/2 at hI
  rw [hcharge] at hI
  have hq : 3*(F.card:ℚ)+3*(A.card:ℚ)+M.card+6*P.card=16 := by linarith
  have hi : 3*F.card+3*A.card+M.card+6*P.card=16 := by exact_mod_cast hq
  change (F.card=4 ∧ A.card=0 ∧ M.card=4 ∧ P.card=0) ∨
    (F.card=3 ∧ A.card=2 ∧ M.card=1 ∧ P.card=0)
  omega

end Main7A2
#print axioms Main7A2.r65c_half_pair_pure
#print axioms Main7A2.r65c_third_owner_signature
