import Main7A2.AuditQuarticMixedArm
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem quartic_nonprivate_has_remote {y w : V} (hy : G.degree y = 4)
    (eyw : G.Adj y w) (h : lowHits G w ≠ {y}) :
    ∃ z, z ≠ y ∧ G.Adj w z ∧ G.degree z ≤ 5 := by
  classical
  by_contra hn
  apply h
  ext z
  rw [mem_singleton]
  constructor
  · intro hz
    obtain ⟨e,hd⟩ := (mem_lowHits G w z).1 hz
    by_contra hzy
    exact hn ⟨z,hzy,e,hd⟩
  · intro he
    subst z
    exact (mem_lowHits G w y).2 ⟨eyw.symm,by omega⟩

/-- Any two actual full neighbours of a quartic with a six
neighbour cannot both have another low neighbour. -/
theorem four_six_no_two_nonprivate (hc : SevenCritical G)
    {x y w u : V} (R : FourSixRoot G x y)
    (hw : w ∈ fullNeighbours G y) (hu : u ∈ fullNeighbours G y)
    (hwu : w ≠ u) (hwn : lowHits G w ≠ {y}) (hun : lowHits G u ≠ {y}) : False := by
  classical
  obtain ⟨eyw,hw7⟩ := (mem_fullNeighbours G y w).1 hw
  obtain ⟨eyu,hu7⟩ := (mem_fullNeighbours G y u).1 hu
  obtain ⟨z,hzy,ewz,hz⟩ := quartic_nonprivate_has_remote R.dy eyw hwn
  obtain ⟨t,hty,eut,ht⟩ := quartic_nonprivate_has_remote R.dy eyu hun
  have hxw : x ≠ w := by intro h; have hx := R.dx; rw [h,hw7] at hx; omega
  have hxu : x ≠ u := by intro h; have hx := R.dx; rw [h,hu7] at hx; omega
  have hxz : x ≠ z := by intro h; rw [← h,R.dx] at hz; omega
  have hxt : x ≠ t := by intro h; rw [← h,R.dx] at ht; omega
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.edge
  obtain ⟨c,hcR⟩ := R.common_singleton hc φ
  have hc' : c ∈ commonPresent φ := by rw [hcR]; simp
  have f := (fanRoot_adj_of_ne eyw.symm hxw.symm eyw.ne.symm).symm
  have g := fanRoot_adj_of_ne ewz hxw.symm eyw.ne.symm
  have j := (fanRoot_adj_of_ne eyu.symm hxu.symm eyu.ne.symm).symm
  have d := fanRoot_adj_of_ne eut hxu.symm eyu.ne.symm
  have main {w u z t : V} (hw7 : G.degree w = 7) (hu7 : G.degree u = 7)
      (hxw : x ≠ w) (hxu : x ≠ u) (hwu : w ≠ u)
      (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t)
      (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
      (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
      (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
      (hf : φ.colour f ≠ c) : False := by
    let a := φ.colour f
    have hax := (R.coverage hc φ hc' hf).resolve_right (fun h => h f rfl)
    have hxcount := φ.degree_add_fanMissing R.edge x
    simp only [R.dx,true_or,ite_true] at hxcount
    obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({a} : Finset (Fin 7)).card < (φ.retainedMissing univ x).card by simp; omega)
    have hab : a ≠ b := fun h => hbn (by simp [h])
    let P : QuarticPalette φ a b c := ⟨hax,(mem_filter.mp hb).2,hab,hc'⟩
    by_cases hj : φ.colour j = c
    · exact quartic_mixed_impossible hc R hw7 hu7 hxw hwu hxz hxt hyz hyt hz ht
        φ P f g j d rfl hj
    have hbx := (R.coverage hc φ hc' hj).resolve_right (fun h => h j rfl)
    have hj' : φ.colour j = b :=
      (P.missing_x_cases R hbx).resolve_left (fun h => φ.proper f j hwu h.symm)
    exact quartic_two_retained_impossible hc R hw7 hu7 hxw hxu hwu hxz hxt hyz hyt hz ht
      φ P f g j d rfl hj'
  by_cases hf : φ.colour f = c
  · have hj : φ.colour j ≠ c := fun h => φ.proper f j hwu (hf.trans h.symm)
    exact main hu7 hw7 hxu hxw hwu.symm hxt hxz hty.symm hzy.symm ht hz j d f g hj
  · exact main hw7 hu7 hxw hxu hwu hxz hxt hzy.symm hty.symm hz ht f g j d hf

theorem four_six_at_least_two_private (hc : SevenCritical G)
    {x y : V} (R : FourSixRoot G x y) (hF : 3 ≤ (fullNeighbours G y).card) :
    ∃ S : Finset V, S ⊆ fullNeighbours G y ∧
      (∀ w ∈ S, lowHits G w = {y}) ∧ 2 ≤ S.card := by
  classical
  let A := (fullNeighbours G y).filter (fun w => lowHits G w = {y})
  let B := (fullNeighbours G y).filter (fun w => lowHits G w ≠ {y})
  have hB : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro w hw u hu
    obtain ⟨hw,hwn⟩ := mem_filter.mp hw
    obtain ⟨hu,hun⟩ := mem_filter.mp hu
    by_contra hne
    exact four_six_no_two_nonprivate hc R hw hu hne hwn hun
  have he : A ∪ B = fullNeighbours G y := by
    ext w
    by_cases h : lowHits G w = {y} <;> simp [A,B,h]
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro w hw hu
    exact (mem_filter.mp hu).2 (mem_filter.mp hw).2
  have hcount := congrArg Finset.card he
  rw [card_union_of_disjoint hd] at hcount
  exact ⟨A,filter_subset _ _,fun w hw => (mem_filter.mp hw).2,by omega⟩

theorem four_six_no_five_neighbour (hc : SevenCritical G)
    {x y : V} (R : FourSixRoot G x y) :
    ∀ v, G.Adj y v → G.degree v ≠ 5 := by
  intro v ev hv
  have hne : x ≠ v := by intro h; have hx := R.dx; rw [h,hv] at hx; omega
  have h := tight_other_neighbours_full G hc ev (by rw [R.dy,hv]) R.edge.symm hne
  have hx := R.dx
  omega

/-- The full 4--6 domain, with no extra hypothesis on the graph
or any colour table. -/
theorem four_six_nonneg (hc : SevenCritical G)
    {x y : V} (R : FourSixRoot G x y) : 0 ≤ clmzCharge G y := by
  classical
  by_cases hs : ∃ s, G.Adj y s ∧ G.degree s = 6 ∧ s ≠ x
  · obtain ⟨s,es,ds,hsx⟩ := hs
    exact four_two_six_nonneg hc R ds hsx es
  have he : insert x (fullNeighbours G y) = G.neighborFinset y := by
    ext w
    constructor
    · intro hw
      rcases mem_insert.mp hw with h | h
      · subst w
        exact (G.mem_neighborFinset y x).2 R.edge.symm
      · exact (G.mem_neighborFinset y w).2 ((mem_fullNeighbours G y w).1 h).1
    · intro hw
      have ew := (G.mem_neighborFinset y w).1 hw
      by_cases hwx : w = x
      · simp [hwx]
      have hsum := critical_adj_degree_sum G hc ew
      have hmax := hc.max_degree_le w
      have hn5 := four_six_no_five_neighbour hc R w ew
      have hn6 : G.degree w ≠ 6 := fun h => hs ⟨w,ew,h,hwx⟩
      have hy := R.dy
      have hw7 : G.degree w = 7 := by omega
      exact mem_insert_of_mem ((mem_fullNeighbours G y w).2 ⟨ew,hw7⟩)
  have hnx : x ∉ fullNeighbours G y := by
    intro h
    have h7 := ((mem_fullNeighbours G y x).1 h).2
    have hx := R.dx
    omega
  have hcard := congrArg Finset.card he
  rw [card_insert_of_notMem hnx,SimpleGraph.card_neighborFinset_eq_degree,R.dy] at hcard
  obtain ⟨S,hS,hpriv,hcnt⟩ := four_six_at_least_two_private hc R (by omega)
  exact four_charge_of_two_private hc R.dy S hS hpriv hcnt

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.quartic_nonprivate_has_remote
#print axioms Main7A2.AuditSpecial.four_six_no_two_nonprivate
#print axioms Main7A2.AuditSpecial.four_six_at_least_two_private
#print axioms Main7A2.AuditSpecial.four_six_no_five_neighbour
#print axioms Main7A2.AuditSpecial.four_six_nonneg
