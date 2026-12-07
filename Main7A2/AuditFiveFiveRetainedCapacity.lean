import Main7A2.AuditFiveFiveArmCapacityGeneral
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V}

namespace FiveFiveRoot
variable (R : FiveFiveRoot G x y)
include R

theorem cubic_arm (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c : Fin 7} {w : V} (hw : w ∈ fullNeighbours G y) (hwC : w ∈ clmzC G)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ≠ c) :
    ∃ z, G.degree z = 3 ∧ Nonempty (FiveFiveArm φ c w z) := by
  obtain ⟨_,hw7⟩ := (mem_fullNeighbours G y w).1 hw
  obtain ⟨_,z,t,_,ewz,hz,_,_⟩ := (mem_clmzC G w).1 hwC
  have hxw : x ≠ w := by intro h; have hx := R.dx; rw [h,hw7] at hx; omega
  have hxz : x ≠ z := by intro h; have hx := R.dx; rw [h,hz] at hx; omega
  have hyz : y ≠ z := by intro h; have hy := R.dy; rw [h,hz] at hy; omega
  exact ⟨z,hz,⟨⟨hxw,hxz,hyz,by omega,f,fanRoot_adj_of_ne ewz hxw.symm f.ne.symm,hf⟩⟩⟩

theorem nongood_arm (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c : Fin 7} {w : V} (hw : w ∈ fullNeighbours G y)
    (hn : w ∉ GoodFiveSlots G y)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ≠ c) :
    ∃ z, Nonempty (FiveFiveArm φ c w z) := by
  classical
  by_cases hC : w ∈ clmzC G
  · obtain ⟨z,_,A⟩ := R.cubic_arm φ hw hC f hf
    exact ⟨z,A⟩
  have hcard : 2 < (lowHits G w).card := by
    by_contra h
    exact hn (mem_filter.mpr ⟨hw,by omega,hC⟩)
  obtain ⟨z,hz,hzn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset V).card < (lowHits G w).card by rw [card_pair R.edge.ne]; omega)
  obtain ⟨ewz,hd⟩ := (mem_lowHits G w z).1 hz
  have hxz : x ≠ z := fun h => hzn (by simp [h])
  have hyz : y ≠ z := fun h => hzn (by simp [h])
  have hw7 := ((mem_fullNeighbours G y w).1 hw).2
  have hxw : x ≠ w := by intro h; have hx := R.dx; rw [h,hw7] at hx; omega
  exact ⟨z,⟨⟨hxw,hxz,hyz,hd,f,fanRoot_adj_of_ne ewz hxw.symm f.ne.symm,hf⟩⟩⟩

theorem three_retained_capacity (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c : Fin 7}
    (hcR : c ∈ commonPresent φ) (hF : 3 ≤ (fullNeighbours G y).card)
    (hret : ∀ w ∈ fullNeighbours G y, ∃ f : (FanRoot G x y).Adj y w, φ.colour f ≠ c) :
    12 ≤ 3*(fullNeighbours G y).card + 3*(GoodFiveSlots G y).card +
      (MidFiveSlots G y).card := by
  classical
  by_cases hgood : (GoodFiveSlots G y).Nonempty
  · have h := card_pos.mpr hgood
    omega
  have hn (w : V) : w ∉ GoodFiveSlots G y := fun h => hgood ⟨w,h⟩
  have hnC (w : V) (hw : w ∈ fullNeighbours G y) : w ∉ clmzC G := by
    intro hwC
    obtain ⟨u,hu,hun⟩ := exists_mem_notMem_of_card_lt_card
      (show ({w} : Finset V).card < (fullNeighbours G y).card by simp; omega)
    have hwu : w ≠ u := fun h => hun (by simp [h])
    obtain ⟨v,hv,hvn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({w,u} : Finset V).card < (fullNeighbours G y).card by rw [card_pair hwu]; omega)
    have hwv : w ≠ v := fun h => hvn (by simp [h])
    have huv : u ≠ v := fun h => hvn (by simp [h])
    obtain ⟨f,hf⟩ := hret w hw
    obtain ⟨j,hj⟩ := hret u hu
    obtain ⟨k,hk⟩ := hret v hv
    obtain ⟨z,hz,⟨A⟩⟩ := R.cubic_arm φ hw hwC f hf
    obtain ⟨t,⟨B⟩⟩ := R.nongood_arm φ hu (hn u) j hj
    obtain ⟨r,⟨D⟩⟩ := R.nongood_arm φ hv (hn v) k hk
    have h := R.arm_triple_degree_sum hc φ hcR A B D hwu hwv huv
    have ht := B.low
    have hr := D.low
    omega
  have he : MidFiveSlots G y = fullNeighbours G y := by
    ext w
    constructor
    · intro h
      exact (mem_filter.mp h).1
    · intro hw
      obtain ⟨f,hf⟩ := hret w hw
      have hw7 := ((mem_fullNeighbours G y w).1 hw).2
      have hxw : x ≠ w := by intro h; have hx := R.dx; rw [h,hw7] at hx; omega
      have hle := five_five_retained_lowHits_le_three hc R.edge R.dx R.dy hxw f.ne φ c
        (mem_filter.mp hcR).2.1 (mem_filter.mp hcR).2.2 f hf
      have hlo : ¬ (lowHits G w).card ≤ 2 := fun h =>
        hn w (mem_filter.mpr ⟨hw,h,hnC w hw⟩)
      exact mem_filter.mpr ⟨hw,by omega,hnC w hw⟩
  rw [he]
  omega

theorem two_retained_six_capacity (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c : Fin 7}
    (hcR : c ∈ commonPresent φ) (hF : 3 ≤ (fullNeighbours G y).card)
    {s : V} (hs : G.degree s = 6)
    (l : (FanRoot G x y).Adj y s) (hl : φ.colour l ≠ c) :
    12 ≤ 3*(fullNeighbours G y).card + 3*(GoodFiveSlots G y).card +
      (MidFiveSlots G y).card := by
  classical
  by_cases hgood : (GoodFiveSlots G y).Nonempty
  · have h := card_pos.mpr hgood
    omega
  let A := (fullNeighbours G y).filter (fun w =>
    ∃ f : (FanRoot G x y).Adj y w, φ.colour f ≠ c)
  let B := (fullNeighbours G y).filter (fun w =>
    ¬ ∃ f : (FanRoot G x y).Adj y w, φ.colour f ≠ c)
  have hB : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro w hw u hu
    obtain ⟨hwF,hwn⟩ := mem_filter.mp hw
    obtain ⟨huF,hun⟩ := mem_filter.mp hu
    obtain ⟨ew,hw7⟩ := (mem_fullNeighbours G y w).1 hwF
    obtain ⟨eu,hu7⟩ := (mem_fullNeighbours G y u).1 huF
    have hwx : w ≠ x := by intro h; have hx := R.dx; rw [← h,hw7] at hx; omega
    have hux : u ≠ x := by intro h; have hx := R.dx; rw [← h,hu7] at hx; omega
    have f := (fanRoot_adj_of_ne ew.symm hwx ew.ne.symm).symm
    have j := (fanRoot_adj_of_ne eu.symm hux eu.ne.symm).symm
    have hf : φ.colour f = c := by by_contra h; exact hwn ⟨f,h⟩
    have hj : φ.colour j = c := by by_contra h; exact hun ⟨j,h⟩
    by_contra h
    exact φ.proper f j h (hf.trans hj.symm)
  have hpart := card_filter_add_card_filter_not (s := fullNeighbours G y)
    (fun w => ∃ f : (FanRoot G x y).Adj y w, φ.colour f ≠ c)
  change A.card + B.card = (fullNeighbours G y).card at hpart
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨u,hu,hun⟩ := exists_mem_notMem_of_card_lt_card
    (show ({w} : Finset V).card < A.card by simp; omega)
  have hwu : w ≠ u := fun h => hun (by simp [h])
  have special (v : V) (hv : v ∈ fullNeighbours G y)
      (f : (FanRoot G x y).Adj y v) (hf : φ.colour f ≠ c) :
      v ∈ clmzC G := by
    by_contra hnC
    have hv7 := ((mem_fullNeighbours G y v).1 hv).2
    have hxv : x ≠ v := by intro h; have hx := R.dx; rw [h,hv7] at hx; omega
    have hle := five_five_six_retained_support_good hc R.edge R.dx R.dy hxv f.ne hs φ c
      (mem_filter.mp hcR).2.1 (mem_filter.mp hcR).2.2 f hf l hl
    exact hgood ⟨v,mem_filter.mpr ⟨hv,hle,hnC⟩⟩
  obtain ⟨hwF,f,hf⟩ := mem_filter.mp hw
  obtain ⟨huF,j,hj⟩ := mem_filter.mp hu
  obtain ⟨z,hz,⟨D⟩⟩ := R.cubic_arm φ hwF (special w hwF f hf) f hf
  obtain ⟨t,ht,⟨E⟩⟩ := R.cubic_arm φ huF (special u huF j hj) j hj
  have h := R.arm_pair_degree_sum hc φ hcR D E hwu
  omega

end FiveFiveRoot
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.cubic_arm
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.nongood_arm
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.three_retained_capacity
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.two_retained_six_capacity
