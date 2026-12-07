import Main7A2.AuditR81R66NearTightVacancy
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
open AuditNear AuditTight
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace FiveFiveRoot
variable {x y : V} (R : FiveFiveRoot G x y)
include R

/-- Left-root version of the short-path projection, in the same
actual deleted-root graph and without transporting the colouring. -/
theorem retained_short_left (hc : SevenCritical G)
    {s : V} (hsx : s ≠ x) (hsy : s ≠ y) (hs : G.degree s ≤ 6)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (hpath : (∃ f : (FanRoot G x y).Adj x s, φ.colour f ≠ γ) ∨
      (∃ (w : V) (f : (FanRoot G x y).Adj x w)
        (g : (FanRoot G x y).Adj s w), w ≠ y ∧ φ.colour f ≠ γ ∧ φ.colour g ≠ γ)) :
    G.degree s = 6 ∧ φ.Missing s γ := by
  classical
  let J := φ.colourMatching γ (G.deleteEdges_le _)
  let H := G.deleteEdges J.edgeSet
  have retain {a b : V} (ed : (FanRoot G x y).Adj a b) (hn : φ.colour ed ≠ γ) :
      H.Adj a b := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(SimpleGraph.deleteEdges_adj.mp ed).1,?_⟩
    intro hm
    obtain ⟨ed',hc'⟩ := SimpleGraph.Subgraph.mem_edgeSet.mp hm
    exact hn hc'
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sx,sy,fx,fy⟩ :=
    near_tight_shave hc R.edge (by rw [R.dx,R.dy]) φ γ hpx hpy
  have hdx' := R.dx
  have hdy' := R.dy
  have hsF : F.degree s = 6 := by
    rcases hpath with ⟨f,hf⟩ | ⟨w,f,g,hwy,hf,hg⟩
    · exact fx s (retain f hf) hsy
    · have hwF := fx w (retain f hf) hwy
      have hwH : H.degree w = 6 := by
        have hl := SimpleGraph.degree_le_of_le hFH (v := w)
        change F.degree w ≤ H.degree w at hl
        have hu := hcap w
        change H.degree w ≤ 6 at hu
        omega
      have gg := (star_of_degree_eq hFH (hwF.trans hwH.symm) (retain g hg).symm).symm
      obtain ⟨ψ⟩ := hF.colour_delete_edge hroot.symm
      exact tight_path_full_of_second_nonfull hF.uncolourable hroot.symm
        (by omega) (by have := R.dx; omega) hwy.symm hsy.symm hsx.symm (sx w (retain f hf)) gg ψ
  have hsub : F ≤ G := hFH.trans (G.deleteEdges_le _)
  have hd := SimpleGraph.degree_le_of_le hsub (v := s)
  refine ⟨by omega,?_⟩
  by_contra hn
  obtain ⟨w,ew,hw⟩ := φ.exists_colour_of_not_missing hn
  have hj : J.Adj s w := ⟨ew,hw⟩
  have hdel := degree_deleteMatching_at (φ.colourMatching_isMatching γ (G.deleteEdges_le _)) hj
  change H.degree s + 1 = G.degree s at hdel
  have hl := SimpleGraph.degree_le_of_le hFH (v := s)
  change F.degree s ≤ H.degree s at hl
  omega

theorem triangle_vacancy_left (hc : SevenCritical G) {s w : V}
    (hsy : s ≠ y) (hwy : w ≠ y) (hs : G.degree s ≤ 6)
    (ex : G.Adj x s) (ew : G.Adj x w) (esw : G.Adj s w) :
    R.UniversalVacancy s := by
  intro φ γ hpx hpy
  let f := fanRoot_spoke_iff.mpr ⟨ex,hsy⟩
  let g := fanRoot_spoke_iff.mpr ⟨ew,hwy⟩
  let l := fanRoot_adj_of_ne esw ex.ne.symm hsy
  by_cases hf : φ.colour f = γ
  · have hg : φ.colour g ≠ γ := fun h => φ.proper g f esw.ne.symm (h.trans hf.symm)
    have hl : φ.colour l ≠ γ := fun h =>
      φ.proper l f.symm ew.ne.symm (h.trans (hf.symm.trans (φ.symmetric f)))
    exact (R.retained_short_left hc ex.ne.symm hsy hs φ γ hpx hpy
      (.inr ⟨w,g,l,hwy,hg,hl⟩)).2
  · exact (R.retained_short_left hc ex.ne.symm hsy hs φ γ hpx hpy (.inl ⟨f,hf⟩)).2

/-- Two distinct common intermediate vertices give a surviving
length-two root path to a nonfull endpoint. -/
theorem two_common_intermediate_vacancy (hc : SevenCritical G) {s w u : V}
    (hsx : s ≠ x) (hsy : s ≠ y) (hs : G.degree s ≤ 6) (hwu : w ≠ u)
    (exw : G.Adj x w) (eyw : G.Adj y w) (exu : G.Adj x u) (eyu : G.Adj y u)
    (esw : G.Adj s w) (esu : G.Adj s u) : R.UniversalVacancy s := by
  intro φ γ hpx hpy
  have one (v : V) (ex : G.Adj x v) (ey : G.Adj y v)
      (es : (FanRoot G x y).Adj s v) (he : φ.colour es ≠ γ) :
      φ.Missing s γ := by
    let f := fanRoot_spoke_iff.mpr ⟨ex,ey.ne.symm⟩
    let g := (fanRoot_adj_of_ne ey.symm ex.ne.symm ey.ne.symm).symm
    by_cases hg : φ.colour g = γ
    · have hf : φ.colour f ≠ γ := by
        intro h
        exact φ.proper f.symm g.symm R.edge.ne
          ((φ.symmetric f.symm).trans (h.trans (hg.symm.trans (φ.symmetric g))))
      exact (R.retained_short_left hc hsx hsy hs φ γ hpx hpy
        (.inr ⟨v,f,es,ey.ne.symm,hf,he⟩)).2
    · exact (R.retained_short hc hsx hsy hs φ γ hpx hpy
        (.inr ⟨v,g,es,ex.ne.symm,hg,he⟩)).2
  let f := fanRoot_adj_of_ne esw hsx hsy
  let g := fanRoot_adj_of_ne esu hsx hsy
  by_cases hf : φ.colour f = γ
  · exact one u exu eyu g (fun h => φ.proper f g hwu (hf.trans h.symm))
  · exact one w exw eyw f hf

theorem universal_degree_six (hc : SevenCritical G) {s : V}
    (hsx : s ≠ x) (hsy : s ≠ y) (hs : G.degree s ≤ 6)
    (hpath : G.Adj y s) (hV : R.UniversalVacancy s) : G.degree s = 6 := by
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.edge
  obtain ⟨γ,hpx,hpy⟩ := five_five_shared_colour hc R.edge R.dx R.dy φ
  let e := (fanRoot_adj_of_ne hpath.symm hsx hsy).symm
  have hm := hV φ γ hpx hpy
  have he : φ.colour e ≠ γ := fun h => hm e.symm ((φ.symmetric e.symm).trans h)
  exact (R.retained_short hc hsx hsy hs φ γ hpx hpy (.inl ⟨e,he⟩)).1

/-- R66 isolation: a universally missing root-adjacent six
cannot have another nonfull neighbour outside the two roots. -/
theorem universal_isolation (hc : SevenCritical G) {s t : V}
    (hsx : s ≠ x) (hsy : s ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (hs : G.degree s = 6) (ht : G.degree t ≤ 6)
    (hV : R.UniversalVacancy s) (hpath : G.Adj x s ∨ G.Adj y s)
    (est : G.Adj s t) : False := by
  have all (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
      (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ) :
      G.degree t = 6 ∧ φ.Missing t γ := by
    have hsg := hV φ γ hpx hpy
    let g := fanRoot_adj_of_ne est.symm htx hty
    have hg : φ.colour g ≠ γ := fun h => hsg g.symm ((φ.symmetric g.symm).trans h)
    rcases hpath with ex | ey
    · let f := fanRoot_spoke_iff.mpr ⟨ex,hsy⟩
      have hf : φ.colour f ≠ γ := fun h => hsg f.symm ((φ.symmetric f.symm).trans h)
      exact R.retained_short_left hc htx hty ht φ γ hpx hpy (.inr ⟨s,f,g,hsy,hf,hg⟩)
    · let f := (fanRoot_adj_of_ne ey.symm hsx hsy).symm
      have hf : φ.colour f ≠ γ := fun h => hsg f.symm ((φ.symmetric f.symm).trans h)
      exact R.retained_short hc htx hty ht φ γ hpx hpy (.inr ⟨s,f,g,hsx,hf,hg⟩)
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.edge
  obtain ⟨γ,hpx,hpy⟩ := five_five_shared_colour hc R.edge R.dx R.dy φ
  exact est.ne (R.universal_unique hc hsx hsy htx hty hs (all φ γ hpx hpy).1 hV
    (fun ψ c hx hy => (all ψ c hx hy).2))

/-- A common six adjacent to the two five-roots has precisely
four full neighbours, not just the three from VAL. -/
theorem common_six_four_full (hc : SevenCritical G) {s : V}
    (hs : G.degree s = 6) (ex : G.Adj x s) (ey : G.Adj y s) :
    (fullNeighbours G s).card = 4 := by
  classical
  have hV := R.common_vacancy hc (by omega : G.degree s ≤ 6) ex ey
  have he : fullNeighbours G s = ((G.neighborFinset s).erase x).erase y := by
    ext v
    constructor
    · intro hv
      obtain ⟨ev,hv7⟩ := (mem_fullNeighbours G s v).1 hv
      have hvx : v ≠ x := by intro h; rw [h,R.dx] at hv7; omega
      have hvy : v ≠ y := by intro h; rw [h,R.dy] at hv7; omega
      exact mem_erase.mpr ⟨hvy,mem_erase.mpr ⟨hvx,(G.mem_neighborFinset s v).2 ev⟩⟩
    · intro hv
      obtain ⟨hvy,hv'⟩ := mem_erase.mp hv
      obtain ⟨hvx,hvN⟩ := mem_erase.mp hv'
      have ev := (G.mem_neighborFinset s v).1 hvN
      have hcap := hc.max_degree_le v
      have hv7 : G.degree v = 7 := by
        by_contra hn
        exact R.universal_isolation hc ex.ne.symm ey.ne.symm hvx hvy hs (by omega) hV (.inl ex) ev
      exact (mem_fullNeighbours G s v).2 ⟨ev,hv7⟩
  rw [he,card_erase_of_mem (mem_erase.mpr ⟨R.edge.ne.symm,(G.mem_neighborFinset s y).2 ey.symm⟩),
    card_erase_of_mem ((G.mem_neighborFinset s x).2 ex.symm),SimpleGraph.card_neighborFinset_eq_degree,hs]

end FiveFiveRoot
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.retained_short_left
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.triangle_vacancy_left
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.two_common_intermediate_vacancy
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.universal_degree_six
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.universal_isolation
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.common_six_four_full
