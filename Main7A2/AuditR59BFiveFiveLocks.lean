import Main7A2.AuditR59TwoSixGoodClosure
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- At most one physical full stem at a five--five root is deleted. -/
theorem five_five_retained_set_card (hc : SevenCritical G)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (c : Fin 7) :
    let A := (fullNeighbours G y).filter (fun w =>
      ∃ f : (FanRoot G x y).Adj y w, φ.colour f ≠ c)
    (fullNeighbours G y).card ≤ A.card + 1 := by
  classical
  dsimp only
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
    have hwx : w ≠ x := by intro h; rw [← h,hw7] at hx; omega
    have hux : u ≠ x := by intro h; rw [← h,hu7] at hx; omega
    have f := (fanRoot_adj_of_ne ew.symm hwx ew.ne.symm).symm
    have j := (fanRoot_adj_of_ne eu.symm hux eu.ne.symm).symm
    have hf : φ.colour f = c := by by_contra h; exact hwn ⟨f,h⟩
    have hj : φ.colour j = c := by by_contra h; exact hun ⟨j,h⟩
    by_contra h
    exact φ.proper f j h (hf.trans hj.symm)
  have hp := card_filter_add_card_filter_not (s := fullNeighbours G y)
    (fun w => ∃ f : (FanRoot G x y).Adj y w, φ.colour f ≠ c)
  change A.card + B.card = (fullNeighbours G y).card at hp
  change (fullNeighbours G y).card ≤ A.card + 1
  omega

theorem B_equality_five_five_no_four_full (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {b x y : V} (hb : b ∈ clmzB G) (e : G.Adj x y)
    (hx : G.degree x = 5) (hy : G.degree y = 5) :
    (fullNeighbours G y).card ≠ 4 := by
  classical
  intro hF
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  obtain ⟨c,hpx,hpy⟩ := five_five_shared_colour hc e hx hy φ
  have h := five_five_retained_set_card hc e hx φ c
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((fullNeighbours G y).filter (fun w =>
    ∃ f : (FanRoot G x y).Adj y w, φ.colour f ≠ c)).card by omega)
  obtain ⟨hwF,f,hf⟩ := mem_filter.mp hw
  have hw7 := ((mem_fullNeighbours G y w).1 hwF).2
  have hxw : x ≠ w := by intro he; rw [he,hw7] at hx; omega
  have hL := five_five_retained_lowHits_le_three hc e hx hy hxw f.ne φ c hpx hpy f hf
  have h4 := B_equality_four_full_saturated hc hS hb hy hF w hwF
  omega

/-- Retaining the second six stem would force at least two good supports
in the B equality region, contradicting its exact weighted capacity. -/
theorem B_equality_five_five_second_stem (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {b x y s : V} (hb : b ∈ clmzB G) (e : G.Adj x y)
    (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hs : G.degree s ≤ 6) (hsx : s ≠ x)
    (hF : (fullNeighbours G y).card = 3)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (c : Fin 7)
    (hpx : ¬ φ.Missing x c) (hpy : ¬ φ.Missing y c)
    (l : (FanRoot G x y).Adj y s) : φ.colour l = c := by
  classical
  by_cases hs5 : G.degree s ≤ 5
  · exact five_five_other_low_stem hc e hx hy hs5 hsx φ c hpx hpy l
  have hs6 : G.degree s = 6 := by omega
  by_contra hl
  let A := (fullNeighbours G y).filter (fun w =>
      ∃ f : (FanRoot G x y).Adj y w, φ.colour f ≠ c)
  have hA : 2 ≤ A.card := by
    have h := five_five_retained_set_card hc e hx φ c
    change (fullNeighbours G y).card ≤ A.card + 1 at h
    omega
  have hC := (B_equality_no_C_or_P hc hS hb).1
  have hsub : A ⊆ GoodFiveSlots G y := by
    intro w hw
    obtain ⟨hwF,f,hf⟩ := mem_filter.mp hw
    have hw7 := ((mem_fullNeighbours G y w).1 hwF).2
    have hxw : x ≠ w := by intro h; rw [h,hw7] at hx; omega
    have hL := five_five_six_retained_support_good hc e hx hy hxw f.ne hs6 φ c hpx hpy f hf l hl
    exact mem_filter.mpr ⟨hwF,hL,by rw [hC]; simp⟩
  have h := card_le_card hsub
  have hsig := (B_equality_five_signature hc hS hb hy).2
  omega

/-- The common stem of the second nonfull neighbour is a
universal physical lock, in every genuine rooted table. -/
theorem B_equality_five_five_second_root_link (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {b x y s : V} (hb : b ∈ clmzB G) (e : G.Adj x y)
    (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hs : G.degree s ≤ 6) (hsx : s ≠ x)
    (hF : (fullNeighbours G y).card = 3)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (c : Fin 7)
    (hpx : ¬ φ.Missing x c) (hpy : ¬ φ.Missing y c)
    (l : (FanRoot G x y).Adj y s) {m : Fin 7} (hm : φ.Missing x m) :
    (φ.twoColour m c).Reachable x y := by
  classical
  by_contra hsep
  have hl := B_equality_five_five_second_stem hc hS hb e hx hy hs hsx hF φ c hpx hpy l
  let ψ := φ.kempeSwap m c x
  have hmissing : ψ.Missing x c :=
    (φ.missing_kempeSwap m c c x x SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hm)
  have hcol := φ.kempeSwap_colour_of_not_reachable m c l hsep
  obtain ⟨d,hdx,hdy⟩ := five_five_shared_colour hc e hx hy ψ
  have h := B_equality_five_five_second_stem hc hS hb e hx hy hs hsx hF ψ d hdx hdy l
  have he : d = c := h.symm.trans (hcol.trans hl)
  exact hdx (he.symm ▸ hmissing)

theorem B_equality_five_five_all_mid (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {b x y s : V} (hb : b ∈ clmzB G) (e : G.Adj x y)
    (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hs : G.degree s ≤ 6) (hsx : s ≠ x)
    (hF : (fullNeighbours G y).card = 3)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (c : Fin 7)
    (hpx : ¬ φ.Missing x c) (hpy : ¬ φ.Missing y c)
    (l : (FanRoot G x y).Adj y s) :
    ∀ w ∈ fullNeighbours G y, (lowHits G w).card = 3 ∧
      ∃ f : (FanRoot G x y).Adj y w, φ.colour f ≠ c := by
  classical
  have hl := B_equality_five_five_second_stem hc hS hb e hx hy hs hsx hF φ c hpx hpy l
  have hret (w : V) (hw : w ∈ fullNeighbours G y) :
      ∃ f : (FanRoot G x y).Adj y w, φ.colour f ≠ c := by
    obtain ⟨ew,hw7⟩ := (mem_fullNeighbours G y w).1 hw
    have hwx : w ≠ x := by intro h; rw [← h,hw7] at hx; omega
    have hws : w ≠ s := by intro h; rw [h] at hw7; omega
    have f := (fanRoot_adj_of_ne ew.symm hwx ew.ne.symm).symm
    exact ⟨f,fun h => φ.proper f l hws (h.trans hl.symm)⟩
  have hC := (B_equality_no_C_or_P hc hS hb).1
  have he : GoodFiveSlots G y ∪ MidFiveSlots G y = fullNeighbours G y := by
    ext w
    constructor
    · intro hw
      rcases mem_union.mp hw with h | h <;> exact (mem_filter.mp h).1
    · intro hw
      obtain ⟨f,hf⟩ := hret w hw
      have hw7 := ((mem_fullNeighbours G y w).1 hw).2
      have hxw : x ≠ w := by intro h; rw [h,hw7] at hx; omega
      have hL := five_five_retained_lowHits_le_three hc e hx hy hxw f.ne φ c hpx hpy f hf
      have hnC : w ∉ clmzC G := by rw [hC]; simp
      by_cases h2 : (lowHits G w).card ≤ 2
      · exact mem_union_left _ (mem_filter.mpr ⟨hw,h2,hnC⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw,by omega,hnC⟩)
  have hd : Disjoint (GoodFiveSlots G y) (MidFiveSlots G y) := by
    apply disjoint_left.mpr
    intro w hw hm
    have h1 := (mem_filter.mp hw).2.1
    have h2 := (mem_filter.mp hm).2.1
    omega
  have hcard := congrArg Finset.card he
  rw [card_union_of_disjoint hd] at hcard
  have hsig := (B_equality_five_signature hc hS hb hy).2
  have hg : (GoodFiveSlots G y).card = 0 := by omega
  intro w hw
  have hmem : w ∈ GoodFiveSlots G y ∪ MidFiveSlots G y := he.symm ▸ hw
  have hm : w ∈ MidFiveSlots G y := (mem_union.mp hmem).resolve_left
    (fun h => by have hp := card_pos.mpr ⟨w,h⟩; omega)
  exact ⟨(mem_filter.mp hm).2.1,hret w hw⟩

/-- A retained support with three low neighbours necessarily sees
both five roots. Its one remote low arm is physical. -/
theorem five_five_retained_mid_common (hc : SevenCritical G)
    {x y w : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hw7 : G.degree w = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (c : Fin 7)
    (hpx : ¬ φ.Missing x c) (hpy : ¬ φ.Missing y c)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ≠ c)
    (hL : (lowHits G w).card = 3) : (FanRoot G x y).Adj x w := by
  classical
  have hxw : x ≠ w := by intro h; rw [h,hw7] at hx; omega
  have hR := five_five_retained_remote_card hc e hx hy hxw f.ne φ c hpx hpy f hf
  have hxy : x ∈ lowHits G w := by
    by_contra hn
    have he : (lowHits G w).erase x = lowHits G w := erase_eq_of_notMem hn
    rw [he] at hR
    have hmem : y ∈ lowHits G w :=
      (mem_lowHits G w y).2 ⟨(fanRoot_adj_iff.mp f).1.symm,by omega⟩
    have h := card_erase_add_one hmem
    omega
  exact fanRoot_spoke_iff.mpr ⟨((mem_lowHits G w x).1 hxy).1.symm,f.ne.symm⟩

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_five_retained_set_card
#print axioms Main7A2.AuditSpecial.B_equality_five_five_no_four_full
#print axioms Main7A2.AuditSpecial.B_equality_five_five_second_stem
#print axioms Main7A2.AuditSpecial.B_equality_five_five_second_root_link
#print axioms Main7A2.AuditSpecial.B_equality_five_five_all_mid
#print axioms Main7A2.AuditSpecial.five_five_retained_mid_common
