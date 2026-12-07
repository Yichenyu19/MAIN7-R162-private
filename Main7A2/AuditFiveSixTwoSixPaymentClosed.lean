import Main7A2.AuditFiveSixTwoSixLegUniform
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem unpaid_two_six_retained_support_card (hc : SevenCritical G)
    {x y s w : V} (R : TwoSixPaymentRoot G x y s) (hxw : x ≠ w)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ∉ commonPresent φ)
    (hu : FiveUnpaid G y) : (lowHits G w).card ≤ 2 := by
  classical
  let L := (lowHits G w).erase y
  have hL : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨hay,haL⟩ := mem_erase.mp ha
    obtain ⟨hby,hbL⟩ := mem_erase.mp hb
    obtain ⟨ea,da⟩ := (mem_lowHits G w a).1 haL
    obtain ⟨eb,db⟩ := (mem_lowHits G w b).1 hbL
    have hxa : x ≠ a := by intro h; rw [← h,R.dx] at da; omega
    have hxb : x ≠ b := by intro h; rw [← h,R.dx] at db; omega
    have ga := fanRoot_adj_of_ne ea hxw.symm f.ne.symm
    have gb := fanRoot_adj_of_ne eb hxw.symm f.ne.symm
    have he := unpaid_two_six_retained_legs_same hc R hxw hxw hxa hxb hay.symm hby.symm
      da db φ f ga f gb hf hf hu
    by_contra hn
    exact φ.proper ga gb hn he
  have hmem : y ∈ lowHits G w :=
    (mem_lowHits G w y).2 ⟨(fanRoot_adj_iff.mp f).1.symm,by rw [R.dy]⟩
  have h := card_erase_add_one hmem
  change L.card + 1 = (lowHits G w).card at h
  omega

/-- Two different retained special supports cannot coexist
in the unpaid three-full/two-six domain. -/
theorem unpaid_two_six_retained_special_pair_impossible (hc : SevenCritical G)
    {x y s w u : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxu : x ≠ u) (hwu : w ≠ u)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (j : (FanRoot G x y).Adj y u)
    (hf : φ.colour f ∉ commonPresent φ) (hj : φ.colour j ∉ commonPresent φ)
    (hwC : w ∈ clmzC G) (huC : u ∈ clmzC G) (hu : FiveUnpaid G y) : False := by
  classical
  obtain ⟨_,z,r,_,ewz,hz,_,_⟩ := (mem_clmzC G w).1 hwC
  obtain ⟨_,t,q,_,eut,ht,_,_⟩ := (mem_clmzC G u).1 huC
  have hxz : x ≠ z := by intro h; rw [← h,R.dx] at hz; omega
  have hxt : x ≠ t := by intro h; rw [← h,R.dx] at ht; omega
  have hyz : y ≠ z := by intro h; rw [← h,R.dy] at hz; omega
  have hyt : y ≠ t := by intro h; rw [← h,R.dy] at ht; omega
  have g := fanRoot_adj_of_ne ewz hxw.symm f.ne.symm
  have d := fanRoot_adj_of_ne eut hxu.symm j.ne.symm
  have hgd := unpaid_two_six_retained_legs_same hc R hxw hxu hxz hxt hyz hyt
    (by omega : G.degree z ≤ 5) (by omega : G.degree t ≤ 5) φ f g j d hf hj hu
  have hzt : z ≠ t := by
    intro h
    subst t
    exact φ.proper g.symm d.symm hwu
      ((φ.symmetric g.symm).trans (hgd.trans (φ.symmetric d.symm).symm))
  have h := five_six_strong_pair_degree_sum hc R.edge R.dx R.dy hxw hxu hxz hxt hyz hyt hzt
    (by omega : G.degree z ≤ 4) (by omega : G.degree t ≤ 4) φ f g j d hf hj hgd
  omega

/-- No colour-table premise remains: two distinct six
neighbours and three full neighbours imply adjusted payment. -/
theorem five_two_six_payment (hc : SevenCritical G)
    {x y s : V} (R : TwoSixPaymentRoot G x y s) :
    (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ) ≤
      clmzCharge G y := by
  classical
  by_contra hn
  have hu : FiveUnpaid G y := lt_of_not_ge hn
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.edge
  have hsR := R.common hc φ hu
  have hxcount := φ.degree_add_fanMissing R.edge x
  simp only [R.dx,true_or,ite_true] at hxcount
  obtain ⟨a,ha⟩ := card_pos.mp
    (show 0 < (φ.retainedMissing univ x).card by omega)
  obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset (Fin 7)).card < (φ.retainedMissing univ x).card by simp; omega)
  have hab : b ≠ a := fun h => hbn (by simp [h])
  have hax := (mem_filter.mp ha).2
  have hbx := (mem_filter.mp hb).2
  have hay : ¬ φ.Missing y a := fun h => hc.no_seven_colour ⟨φ.restoreEdge a hax h⟩
  have hby : ¬ φ.Missing y b := fun h => hc.no_seven_colour ⟨φ.restoreEdge b hbx h⟩
  obtain ⟨w,f,hfa⟩ := φ.exists_colour_of_not_missing hay
  obtain ⟨u,j,hjb⟩ := φ.exists_colour_of_not_missing hby
  have hwx : w ≠ x := by
    intro h
    subst w
    exact (fanRoot_adj_iff.mp f).2 (Sym2.eq_swap (a := y) (b := x))
  have hux : u ≠ x := by
    intro h
    subst u
    exact (fanRoot_adj_iff.mp j).2 (Sym2.eq_swap (a := y) (b := x))
  have hf : φ.colour f ∉ commonPresent φ := by
    rw [hfa]
    exact fun h => (mem_filter.mp h).2.1 hax
  have hj : φ.colour j ∉ commonPresent φ := by
    rw [hjb]
    exact fun h => (mem_filter.mp h).2.1 hbx
  have hws : w ≠ s := by
    intro h
    subst w
    exact hf hsR
  have hus : u ≠ s := by
    intro h
    subst u
    exact hj hsR
  have hwu : w ≠ u := by
    intro h
    subst u
    exact hab (hjb.symm.trans hfa)
  have allfull := five_two_six_other_full R.edge (fanRoot_adj_iff.mp R.stemS).1 R.dx R.dy R.ds R.sx R.count
  have hw := allfull w (fanRoot_adj_iff.mp f).1 hwx hws
  have hud := allfull u (fanRoot_adj_iff.mp j).1 hux hus
  have hwL := unpaid_two_six_retained_support_card hc R hwx.symm φ f hf hu
  have huL := unpaid_two_six_retained_support_card hc R hux.symm φ j hj hu
  have h4 : ∀ v, G.Adj y v → G.degree v ≠ 4 := by
    intro v ev hv
    have hne : x ≠ v := by
      intro h
      have hx := R.dx
      rw [h,hv] at hx
      omega
    have h := tight_other_neighbours_full G hc ev (by rw [R.dy,hv]) R.edge.symm hne
    have hx := R.dx
    omega
  have special {v : V} (ev : G.Adj y v) (hv : G.degree v = 7)
      (hL : (lowHits G v).card ≤ 2) : v ∈ clmzC G := by
    by_contra hc'
    have hgood : v ∈ GoodFiveSlots G y :=
      mem_filter.mpr ⟨(mem_fullNeighbours G y v).2 ⟨ev,hv⟩,hL,hc'⟩
    have hp := card_pos.mpr (show (GoodFiveSlots G y).Nonempty from ⟨v,hgood⟩)
    have hcnt := R.count
    exact hn (five_payment_of_weighted_capacity_R42 hc R.dy h4 (by omega))
  exact unpaid_two_six_retained_special_pair_impossible hc R hwx.symm hux.symm hwu φ f j hf hj
    (special (fanRoot_adj_iff.mp f).1 hw hwL) (special (fanRoot_adj_iff.mp j).1 hud huL) hu

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.unpaid_two_six_retained_support_card
#print axioms Main7A2.AuditSpecial.unpaid_two_six_retained_special_pair_impossible
#print axioms Main7A2.AuditSpecial.five_two_six_payment
