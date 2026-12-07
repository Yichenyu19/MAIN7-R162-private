import Main7A2.AuditFiveFiveTriangle
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem five_five_other_low_stem (hc : SevenCritical G)
    {x y w : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hw : G.degree w ≤ 5) (hwx : w ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (f : (FanRoot G x y).Adj y w) : φ.colour f = γ := by
  classical
  by_contra hn
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sy,fy⟩ :=
    five_five_shave hc e hx hy φ γ hpx hpy
  have h : (G.deleteEdges (φ.colourMatching γ (G.deleteEdges_le _)).edgeSet).Adj y w := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(SimpleGraph.deleteEdges_adj.mp f).1,?_⟩
    intro hm
    obtain ⟨ed,he⟩ := SimpleGraph.Subgraph.mem_edgeSet.mp hm
    exact hn he
  have h6 := fy w h hwx
  have hsub : F ≤ G := hFH.trans (G.deleteEdges_le _)
  have hle := SimpleGraph.degree_le_of_le hsub (v := w)
  omega

theorem five_five_retained_lowHits_le_three (hc : SevenCritical G)
    {x y w : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hyw : y ≠ w)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ≠ γ) :
    (lowHits G w).card ≤ 3 := by
  classical
  let R := ((lowHits G w).erase x).erase y
  have hR : R.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨hay,ha'⟩ := mem_erase.mp ha
    obtain ⟨hax,haL⟩ := mem_erase.mp ha'
    obtain ⟨hby,hb'⟩ := mem_erase.mp hb
    obtain ⟨hbx,hbL⟩ := mem_erase.mp hb'
    obtain ⟨ea,da⟩ := (mem_lowHits G w a).1 haL
    obtain ⟨eb,db⟩ := (mem_lowHits G w b).1 hbL
    have ga := fanRoot_adj_of_ne ea hxw.symm hyw.symm
    have gb := fanRoot_adj_of_ne eb hxw.symm hyw.symm
    have ca := five_five_low_arm hc e hx hy hxw hax.symm hay.symm da φ γ hpx hpy f ga hf
    have cb := five_five_low_arm hc e hx hy hxw hbx.symm hby.symm db φ γ hpx hpy f gb hf
    by_contra hn
    exact φ.proper ga gb hn (ca.trans cb.symm)
  have hs : lowHits G w ⊆ ({x,y} : Finset V) ∪ R := by
    intro v hv
    by_cases h1 : v = x
    · exact mem_union_left _ (by simp [h1])
    by_cases h2 : v = y
    · exact mem_union_left _ (by simp [h2])
    exact mem_union_right _ (mem_erase.mpr ⟨h2,mem_erase.mpr ⟨h1,hv⟩⟩)
  have h := card_le_card hs
  have h' := card_union_le ({x,y} : Finset V) R
  have h2 : ({x,y} : Finset V).card = 2 := by simp [e.ne]
  omega

theorem C5_two_clean_triangle_on_stem (hc : SevenCritical G) (h5 : AllC5 G)
    (hz : (ActualClean G).card = 2)
    {x y w : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (eyw : G.Adj y w) (hwC : w ∈ clmzC G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ) :
    ∃ f : (FanRoot G x y).Adj y w, φ.colour f = γ := by
  classical
  obtain ⟨z,s,hz3,hs5,ezw,ews⟩ := h5 w hwC
  have hw7 := ((mem_clmzC G w).1 hwC).1
  have hsne : s ≠ z := by intro h; rw [h,hz3] at hs5; omega
  have hp := special_lowHits_pair hc ezw hz3 hw7 (by omega) hsne ews
  have hmem := (mem_lowHits G w y).2 ⟨eyw.symm,by omega⟩
  rw [hp] at hmem
  simp only [mem_insert,mem_singleton] at hmem
  have hys : y = s := hmem.resolve_left (fun h => by rw [h,hz3] at hy; omega)
  have hcard := card_erase_add_one ((G.mem_neighborFinset z w).2 ezw)
  rw [SimpleGraph.card_neighborFinset_eq_degree,hz3] at hcard
  obtain ⟨u,hu⟩ := card_pos.mp
    (show 0 < ((G.neighborFinset z).erase w).card by omega)
  obtain ⟨huw,ezu⟩ := mem_erase.mp hu
  have ezu' := (G.mem_neighborFinset z u).1 ezu
  obtain ⟨ewu,hu7,_⟩ := C5_two_clean_private_stars hc ezw hz3 hwC hs5 ews hz u ezu' huw
  exact five_five_cubic_triangle_stem hc e hx hy hw7 hu7 hz3 eyw ezw.symm ewu ezu'.symm φ γ hpx hpy

theorem two_clean_five_two_five_no_C (hc : SevenCritical G) (h5 : AllC5 G)
    (hz : (ActualClean G).card = 2)
    {x y t w : V} (exy : G.Adj x y) (eyt : G.Adj y t)
    (hx : G.degree x = 5) (hy : G.degree y = 5) (ht : G.degree t = 5)
    (htx : t ≠ x) (eyw : G.Adj y w) : w ∉ clmzC G := by
  classical
  intro hwC
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour exy
  obtain ⟨γ,hpx,hpy⟩ := five_five_shared_colour hc exy hx hy φ
  obtain ⟨f,hf⟩ := C5_two_clean_triangle_on_stem hc h5 hz exy hx hy eyw hwC φ γ hpx hpy
  have g := (fanRoot_adj_of_ne eyt.symm htx eyt.ne.symm).symm
  have hg := five_five_other_low_stem hc exy hx hy (by omega : G.degree t ≤ 5) htx φ γ hpx hpy g
  have hw7 := ((mem_clmzC G w).1 hwC).1
  have hwt : w ≠ t := by intro h; rw [h,ht] at hw7; omega
  exact φ.proper f g hwt (hf.trans hg.symm)

/-- Two physical five neighbours guarantee the exact local capacity
in the two-clean C5 branch, without a payment or receiver premise. -/
theorem two_clean_five_two_five_capacity (hc : SevenCritical G) (h5 : AllC5 G)
    (hz : (ActualClean G).card = 2)
    {x y t : V} (exy : G.Adj x y) (eyt : G.Adj y t)
    (hx : G.degree x = 5) (hy : G.degree y = 5) (ht : G.degree t = 5)
    (htx : t ≠ x) :
    12 ≤ 3*(fullNeighbours G y).card + 3*(GoodFiveSlots G y).card +
      (MidFiveSlots G y).card := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour exy
  obtain ⟨γ,hpx,hpy⟩ := five_five_shared_colour hc exy hx hy φ
  have g := (fanRoot_adj_of_ne eyt.symm htx eyt.ne.symm).symm
  have hg := five_five_other_low_stem hc exy hx hy (by omega : G.degree t ≤ 5) htx φ γ hpx hpy g
  have hF : 3 ≤ (fullNeighbours G y).card := by
    have hv := hc.vizing_adjacency exy.symm
    let A := (G.neighborFinset y).filter (fun w => G.degree w = 7 ∧ w ≠ x)
    change 8 ≤ G.degree x + A.card at hv
    have hs : A ⊆ fullNeighbours G y := by
      intro w hw
      obtain ⟨hm,h7,_⟩ := mem_filter.mp hw
      exact (mem_fullNeighbours G y w).2 ⟨(G.mem_neighborFinset y w).1 hm,h7⟩
    have hh := card_le_card hs
    omega
  have he : GoodFiveSlots G y ∪ MidFiveSlots G y = fullNeighbours G y := by
    ext w
    constructor
    · intro hw
      rcases mem_union.mp hw with h | h <;> exact (mem_filter.mp h).1
    · intro hw
      obtain ⟨eyw,hw7⟩ := (mem_fullNeighbours G y w).1 hw
      have hxw : x ≠ w := by intro h; rw [h,hw7] at hx; omega
      have hwt : w ≠ t := by intro h; rw [h,ht] at hw7; omega
      have f := (fanRoot_adj_of_ne eyw.symm hxw.symm eyw.ne.symm).symm
      have hf : φ.colour f ≠ γ := fun h => φ.proper f g hwt (h.trans hg.symm)
      have hle := five_five_retained_lowHits_le_three hc exy hx hy hxw eyw.ne φ γ hpx hpy f hf
      have hnC := two_clean_five_two_five_no_C hc h5 hz exy eyt hx hy ht htx eyw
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
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_five_other_low_stem
#print axioms Main7A2.AuditSpecial.five_five_retained_lowHits_le_three
#print axioms Main7A2.AuditSpecial.C5_two_clean_triangle_on_stem
#print axioms Main7A2.AuditSpecial.two_clean_five_two_five_no_C
#print axioms Main7A2.AuditSpecial.two_clean_five_two_five_capacity
