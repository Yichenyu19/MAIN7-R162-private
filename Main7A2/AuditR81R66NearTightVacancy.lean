import Main7A2.AuditR80R66AppendixPClosed
import Main7A2.AuditNearTightProjection
import Main7A2.AuditFiveFivePairLockGeneral
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
open NearOrbit AuditTight AuditNear
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace FiveFiveRoot
variable {x y : V} (R : FiveFiveRoot G x y)
include R

/-- A true root table has a universal vacancy at s, in the sense
that every common present root colour is missing at s. -/
def UniversalVacancy (_R : FiveFiveRoot G x y) (s : V) : Prop :=
  ∀ (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7),
    ¬ φ.Missing x γ → ¬ φ.Missing y γ → φ.Missing s γ

/-- A surviving length-one or length-two path through a genuine
root star forces a nonfull target to be six and miss gamma. -/
theorem retained_short (hc : SevenCritical G)
    {s : V} (hsx : s ≠ x) (hsy : s ≠ y) (hs : G.degree s ≤ 6)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (hpath : (∃ f : (FanRoot G x y).Adj y s, φ.colour f ≠ γ) ∨
      (∃ (w : V) (f : (FanRoot G x y).Adj y w)
        (g : (FanRoot G x y).Adj s w), w ≠ x ∧ φ.colour f ≠ γ ∧ φ.colour g ≠ γ)) :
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
  have ht : G.degree x + G.degree y = 10 := by rw [R.dx,R.dy]
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sx,sy,fx,fy⟩ :=
    near_tight_shave hc R.edge ht φ γ hpx hpy
  have hsF : F.degree s = 6 := by
    rcases hpath with ⟨f,hf⟩ | ⟨w,f,g,hwx,hf,hg⟩
    · exact fy s (retain f hf) hsx
    · have hwF := fy w (retain f hf) hwx
      have hwH : H.degree w = 6 := by
        have hl := SimpleGraph.degree_le_of_le hFH (v := w)
        change F.degree w ≤ H.degree w at hl
        have hu := hcap w
        change H.degree w ≤ 6 at hu
        omega
      have gg := (star_of_degree_eq hFH (hwF.trans hwH.symm) (retain g hg).symm).symm
      obtain ⟨ψ⟩ := hF.colour_delete_edge hroot
      exact tight_path_full_of_second_nonfull hF.uncolourable hroot
        (by omega) (by have := R.dy; omega) hwx.symm hsx.symm hsy.symm (sy w (retain f hf)) gg ψ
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

/-- Both legs of a common neighbour cannot be removed by one
colour matching. -/
theorem common_vacancy (hc : SevenCritical G) {s : V}
    (hs : G.degree s ≤ 6) (ex : G.Adj x s) (ey : G.Adj y s) :
    R.UniversalVacancy s := by
  intro φ γ hpx hpy
  let f := fanRoot_spoke_iff.mpr ⟨ex,ey.ne.symm⟩
  let g := (fanRoot_adj_of_ne ey.symm ex.ne.symm ey.ne.symm).symm
  by_cases hg : φ.colour g = γ
  · have hf : φ.colour f ≠ γ := by
      intro h
      exact φ.proper f.symm g.symm R.edge.ne ((φ.symmetric f.symm).trans (h.trans (hg.symm.trans (φ.symmetric g))))
    let J := φ.colourMatching γ (G.deleteEdges_le _)
    let H := G.deleteEdges J.edgeSet
    have hxs : H.Adj x s := by
      apply SimpleGraph.deleteEdges_adj.mpr
      refine ⟨ex,?_⟩
      intro hm
      obtain ⟨ed,hc'⟩ := SimpleGraph.Subgraph.mem_edgeSet.mp hm
      exact hf hc'
    obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sx,sy,fx,fy⟩ :=
      near_tight_shave hc R.edge (by rw [R.dx,R.dy]) φ γ hpx hpy
    have hsF := fx s hxs ey.ne.symm
    by_contra hn
    obtain ⟨w,ew,hw⟩ := φ.exists_colour_of_not_missing hn
    have hj : J.Adj s w := ⟨ew,hw⟩
    have hd := degree_deleteMatching_at (φ.colourMatching_isMatching γ (G.deleteEdges_le _)) hj
    change H.degree s + 1 = G.degree s at hd
    have hle := SimpleGraph.degree_le_of_le hFH (v := s)
    change F.degree s ≤ H.degree s at hle
    omega
  · exact (R.retained_short hc ex.ne.symm ey.ne.symm hs φ γ hpx hpy (.inl ⟨g,hg⟩)).2

/-- A root-adjacent target in a triangle has a surviving short
path in every root table. -/
theorem triangle_vacancy (hc : SevenCritical G) {s w : V}
    (hsx : s ≠ x) (hwx : w ≠ x) (hs : G.degree s ≤ 6)
    (ey : G.Adj y s) (ew : G.Adj y w) (esw : G.Adj s w) :
    R.UniversalVacancy s := by
  intro φ γ hpx hpy
  let f := (fanRoot_adj_of_ne ey.symm hsx ey.ne.symm).symm
  let g := (fanRoot_adj_of_ne ew.symm hwx ew.ne.symm).symm
  let l := fanRoot_adj_of_ne esw hsx ey.ne.symm
  by_cases hf : φ.colour f = γ
  · have hg : φ.colour g ≠ γ := fun h => φ.proper g f esw.ne.symm (h.trans hf.symm)
    have hl : φ.colour l ≠ γ := fun h =>
      φ.proper l f.symm ew.ne.symm (h.trans (hf.symm.trans (φ.symmetric f)))
    exact (R.retained_short hc hsx ey.ne.symm hs φ γ hpx hpy
      (.inr ⟨w,g,l,hwx,hg,hl⟩)).2
  · exact (R.retained_short hc hsx ey.ne.symm hs φ γ hpx hpy (.inl ⟨f,hf⟩)).2

theorem universal_link (hc : SevenCritical G) {s r : V}
    (hsx : s ≠ x) (hsy : s ≠ y) (hs : G.degree s = 6)
    (hV : R.UniversalVacancy s)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {γ m : Fin 7}
    (hcR : γ ∈ commonPresent φ) (hr : r = x ∨ r = y) (hm : φ.Missing r m) :
    (φ.twoColour m γ).Reachable s r := by
  classical
  by_contra hn
  let ψ := φ.kempeSwap m γ s
  have hR := common_outside_swap_preserve hc R.edge φ hcR hr hm hn
  have hψ : γ ∈ commonPresent ψ := hR.symm ▸ hcR
  have hg := hV ψ γ (mem_filter.mp hψ).2.1 (mem_filter.mp hψ).2.2
  have hsm := (φ.missing_kempeSwap m γ γ s s SimpleGraph.Reachable.rfl).1 hg
  rw [Equiv.swap_apply_right] at hsm
  have hsg := hV φ γ (mem_filter.mp hcR).2.1 (mem_filter.mp hcR).2.2
  have hmg : m ≠ γ := by
    intro h
    subst m
    rcases hr with rfl | rfl
    · exact (mem_filter.mp hcR).2.1 hm
    · exact (mem_filter.mp hcR).2.2 hm
  have hsub : ({m,γ}:Finset (Fin 7)) ⊆ φ.retainedMissing univ s := by
    intro c hc'
    simp only [mem_insert,mem_singleton] at hc'
    rcases hc' with rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _,hsm⟩
    · exact mem_filter.mpr ⟨mem_univ _,hsg⟩
  have hle := card_le_card hsub
  rw [card_pair hmg,remote_missing_card R.edge hsx hsy φ,hs] at hle
  omega

/-- No two distinct six-vertices can universally miss the common
colour of the same genuine 5--5 root. -/
theorem universal_unique (hc : SevenCritical G) {s t : V}
    (hsx : s ≠ x) (hsy : s ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (hs : G.degree s = 6) (ht : G.degree t = 6)
    (hS : R.UniversalVacancy s) (hT : R.UniversalVacancy t) : s = t := by
  classical
  by_contra hne
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.edge
  obtain ⟨γ,hpx,hpy⟩ := five_five_shared_colour hc R.edge R.dx R.dy φ
  have hγ : γ ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,hpx,hpy⟩
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ x).card by
    have h := φ.degree_add_fanMissing R.edge x
    simp only [R.dx,true_or,ite_true] at h
    omega)
  have hmx := (mem_filter.mp hm).2
  have hmg : m ≠ γ := fun h => hpx (h ▸ hmx)
  have present (v : V) (hvx : v ≠ x) (hvy : v ≠ y) (hv : G.degree v = 6)
      (hvg : φ.Missing v γ) : ¬ φ.Missing v m := by
    intro hvm
    have hsub : ({m,γ}:Finset (Fin 7)) ⊆ φ.retainedMissing univ v := by
      intro c hc'
      simp only [mem_insert,mem_singleton] at hc'
      rcases hc' with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _,hvm⟩
      · exact mem_filter.mpr ⟨mem_univ _,hvg⟩
    have hle := card_le_card hsub
    rw [card_pair hmg,remote_missing_card R.edge hvx hvy φ,hv] at hle
    omega
  have hsg := hS φ γ hpx hpy
  have htg := hT φ γ hpx hpy
  have hsl := R.universal_link hc hsx hsy hs hS φ hγ (.inl rfl) hmx
  have htl := R.universal_link hc htx hty ht hT φ hγ (.inl rfl) hmx
  exact φ.three_kempe_ends_separate hsx.symm htx.symm hne
    (endpoint_of_missing_present φ hmx hpx)
    (endpoint_of_present_missing φ (present s hsx hsy hs hsg) hsg)
    (endpoint_of_present_missing φ (present t htx hty ht htg) htg) hsl.symm htl.symm

end FiveFiveRoot
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.retained_short
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.common_vacancy
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.triangle_vacancy
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.universal_link
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.universal_unique
