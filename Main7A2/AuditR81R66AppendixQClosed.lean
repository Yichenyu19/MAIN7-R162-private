import Main7A2.AuditR81R66MultiSixStar
open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace AdjacentTail
variable {x y : V} (T : AdjacentTail G x y)
include T

theorem common_locked (hc : SevenCritical G) {z v w : V}
    (hz : G.degree z = 3) (hv : G.degree v = 7)
    (e : G.Adj z v) (hw : w ∈ T.common) (evw : G.Adj v w)
    (φ : ProperEdgeColouring (FanRoot G z v) 7) (b : Fin 7)
    (hzb : ¬ φ.Missing z b) (hvb : ¬ φ.Missing v b) :
    φ.colour (cubicStarCore_le_root z v
      ⟨evw,e.ne.symm,by
        have hd := ((mem_fullNeighbours G x w).1 (mem_filter.mp hw).1).2
        intro he; rw [he,hz] at hd; omega⟩) = b := by
  obtain ⟨hwX,eyw⟩ := mem_filter.mp hw
  obtain ⟨exw,hw7⟩ := (mem_fullNeighbours G x w).1 hwX
  have hx5 := T.root.dx
  have hy5 := T.root.dy
  have hzw : z ≠ w := by intro h; rw [← h,hz] at hw7; omega
  have hzx : z ≠ x := by intro h; rw [h,hx5] at hz; omega
  have hvx : v ≠ x := by intro h; rw [h,hx5] at hv; omega
  have hzy : z ≠ y := by intro h; rw [h,hy5] at hz; omega
  have hvy : v ≠ y := by intro h; rw [h,hy5] at hv; omega
  by_contra hn
  exact AuditReceiver.no_two_low_legs_on_retained_stem hc e hz hv
    (by omega : G.degree x ≤ 5) (by omega : G.degree y ≤ 5)
    hzw hzx hvx hzy hvy T.root.edge.ne φ b hzb hvb
    (cubicStarCore_le_root z v ⟨evw,e.ne.symm,hzw.symm⟩) hn
    (cubicStarCore_le_root z v ⟨exw,hzx.symm,hzw.symm⟩)
    (cubicStarCore_le_root z v ⟨eyw,hzy.symm,hzw.symm⟩)

theorem common_neighbour_cap (hc : SevenCritical G) {z v : V}
    (hz : G.degree z = 3) (hv : G.degree v = 7)
    (e : G.Adj z v) :
    ((T.common).filter (G.Adj v)).card ≤ 1 := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  obtain ⟨b,hzb,hvb⟩ := AuditReceiver.exists_shared_colour hc e hz hv φ
  apply card_le_one.mpr
  intro w hw u hu
  obtain ⟨hwC,evw⟩ := mem_filter.mp hw
  obtain ⟨huC,evu⟩ := mem_filter.mp hu
  have hw7 := ((mem_fullNeighbours G x w).1 (mem_filter.mp hwC).1).2
  have hu7 := ((mem_fullNeighbours G x u).1 (mem_filter.mp huC).1).2
  have hwz : w ≠ z := by intro h; rw [h,hz] at hw7; omega
  have huz : u ≠ z := by intro h; rw [h,hz] at hu7; omega
  let f : (FanRoot G z v).Adj v w := cubicStarCore_le_root z v ⟨evw,e.ne.symm,hwz⟩
  let g : (FanRoot G z v).Adj v u := cubicStarCore_le_root z v ⟨evu,e.ne.symm,huz⟩
  have hf : φ.colour f = b := T.common_locked hc hz hv e hwC evw φ b hzb hvb
  have hg : φ.colour g = b := T.common_locked hc hz hv e huC evu φ b hzb hvb
  by_contra hn
  exact φ.proper f g hn (hf.trans hg.symm)

theorem single_cubic_legs (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hg : (degreeClass G 3).card = 1) {z v : V}
    (hz : G.degree z = 3) (e : G.Adj z v) :
    ∃ w ∈ T.common, G.Adj v w ∧ ∃ s, G.degree s = 6 ∧ G.Adj v s := by
  classical
  let L := privateCubicSupports G
  let P := ActualFiveReceivers G
  let Q := degreeClass G 7
  have hv7 := r68_cubic_neighbours_full hc hS hz e
  have hvL : v ∈ L := by
    apply mem_sdiff.mpr
    refine ⟨mem_filter.mpr ⟨(mem_degreeClass G v 7).2 hv7,?_⟩,?_⟩
    · rw [r35c_neighboursIn_card]
      have hm : z ∈ (degreeClass G 3).filter (G.Adj v) :=
        mem_filter.mpr ⟨(mem_degreeClass G z 3).2 hz,e.symm⟩
      have h := card_pos.mpr (show ((degreeClass G 3).filter (G.Adj v)).Nonempty from ⟨z,hm⟩)
      omega
    · rw [r67_C_empty_low_excess hc hS]; simp
  have hL := r35c_private_cubic_slots G hc hS (no_B_at_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty,Nat.add_zero,hg] at hL
  change L.card = 3 at hL
  have hA : ((L.filter (G.Adj v)).card : ℤ) ≤ 2 := by
    have h := r77_nin_self_le (G := G) L hvL
    rw [r35c_neighboursIn_card] at h
    omega
  have hB : (P.filter (G.Adj v)).card ≤ 2 := by
    have h := card_le_card (filter_subset (G.Adj v) P)
    have hp := T.receivers_two
    change P.card = 2 at hp
    omega
  have hC := T.common_neighbour_cap hc hz hv7 e
  have hpool : Q.filter (G.Adj v) =
      (L.filter (G.Adj v) ∪ P.filter (G.Adj v)) ∪ T.common.filter (G.Adj v) := by
    change (degreeClass G 7).filter (G.Adj v) = _
    rw [T.pool]
    ext w
    simp only [AdjacentTail.common,mem_filter,mem_union]
    dsimp [L,P]
    tauto
  have hfull := full_count_val G hc e.symm
  rw [hz,r35c_neighboursIn_card] at hfull
  change 8 ≤ 3 + ((Q.filter (G.Adj v)).card : ℤ) at hfull
  have hu := card_union_le (L.filter (G.Adj v)) (P.filter (G.Adj v))
  have hu' := card_union_le (L.filter (G.Adj v) ∪ P.filter (G.Adj v)) (T.common.filter (G.Adj v))
  have hsum : (Q.filter (G.Adj v)).card ≤ 4 + (T.common.filter (G.Adj v)).card := by
    rw [hpool]
    omega
  have hQ : (Q.filter (G.Adj v)).card = 5 := by omega
  have h6 := r77_cubic_full_six_sum hc hS T.no_four hvL
  rw [r35c_neighboursIn_card,r35c_neighboursIn_card] at h6
  change ((Q.filter (G.Adj v)).card : ℤ) + (((degreeClass G 6).filter (G.Adj v)).card:ℤ) = 6 at h6
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (T.common.filter (G.Adj v)).card by omega)
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < ((degreeClass G 6).filter (G.Adj v)).card by omega)
  exact ⟨w,(mem_filter.mp hw).1,(mem_filter.mp hw).2,s,(mem_degreeClass G s 6).1 (mem_filter.mp hs).1,(mem_filter.mp hs).2⟩

theorem single_cubic_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hg : (degreeClass G 3).card = 1) : False := by
  classical
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (degreeClass G 3).card by omega)
  have hz3 := (mem_degreeClass G z 3).1 hz
  let N := G.neighborFinset z
  have hN : N.card = 3 := by simpa [N] using hz3
  let E : Fin 3 ≃ {v : V // v ∈ N} := Fintype.equivOfCardEq (by simp [hN])
  let sup (i : Fin 3) : V := (E i).val
  have es (i : Fin 3) : G.Adj z (sup i) := (G.mem_neighborFinset z _).1 (E i).property
  have ht (i : Fin 3) := T.single_cubic_legs hc hS hg hz3 (es i)
  choose w hw ew s hs ef using ht
  have ds (i : Fin 3) := r68_cubic_neighbours_full hc hS hz3 (es i)
  have dt (i : Fin 3) : G.degree (w i) = 7 :=
    ((mem_fullNeighbours G x (w i)).1 (mem_filter.mp (hw i)).1).2
  let S : MultiSixCubicStar G z := {
    support := sup
    tip := w
    six := s
    inj := fun a b h => E.injective (Subtype.ext h)
    dx := hz3
    es := es
    exhaust := fun v ev => by
      let q : {v : V // v ∈ N} := ⟨v,(G.mem_neighborFinset z v).2 ev⟩
      exact ⟨E.symm q,congrArg Subtype.val (E.apply_symm_apply q)⟩
    ds := ds
    dt := dt
    dSix := hs
    et := ew
    eSix := ef
    locked := fun i φ b hzb hvb => T.common_locked hc hz3 (ds i) (es i) (hw i) (ew i) φ b hzb hvb }
  exact S.impossible hc

/-- Full Q tail, with the wide-core entrance stated explicitly. -/
theorem no_cubics (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    (degreeClass G 3).card = 0 := by
  by_contra hn
  exact T.single_cubic_impossible hc hS (T.remaining_profile hc hS (by omega)).1

end AdjacentTail
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.AdjacentTail.common_locked
#print axioms Main7A2.AuditSpecial.AdjacentTail.single_cubic_legs
#print axioms Main7A2.AuditSpecial.AdjacentTail.single_cubic_impossible
#print axioms Main7A2.AuditSpecial.AdjacentTail.no_cubics
