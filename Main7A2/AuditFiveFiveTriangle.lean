import Main7A2.AuditC5TwoCleanStructure
import Main7A2.TightLongPhysical

open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A true 5--5 root has a common present colour in every root table. -/
theorem five_five_shared_colour (hc : SevenCritical G)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    ∃ γ : Fin 7, ¬ φ.Missing x γ ∧ ¬ φ.Missing y γ := by
  classical
  let A := φ.retainedMissing univ x
  let B := φ.retainedMissing univ y
  have ha := φ.degree_add_fanMissing e x
  have hb := φ.degree_add_fanMissing e y
  simp only [hx,true_or,ite_true] at ha
  simp only [hy,or_true,ite_true] at hb
  change 5 + A.card = 8 at ha
  change 5 + B.card = 8 at hb
  have hc' := card_union_le A B
  have hlt : (A ∪ B).card < (univ : Finset (Fin 7)).card := by
    simp only [card_univ,Fintype.card_fin]
    omega
  obtain ⟨γ,_,hn⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨γ,by simpa [A,retainedMissing] using
    (show γ ∉ A from fun h => hn (mem_union_left B h)),
    by simpa [B,retainedMissing] using
    (show γ ∉ B from fun h => hn (mem_union_right A h))⟩

/-- Delete the actual common colour; both degrees are forced to four
in one real edge-minimal six-colour obstruction. -/
theorem five_five_shave (hc : SevenCritical G)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ) :
    let J := φ.colourMatching γ (G.deleteEdges_le _)
    let H := G.deleteEdges J.edgeSet
    ∃ F ≤ H, EdgeMinimalObstruction F 6 ∧ F.Adj x y ∧
      F.degree x = 4 ∧ F.degree y = 4 ∧ (∀ v, H.degree v ≤ 6) ∧
      (∀ v, H.Adj y v → F.Adj y v) ∧
      (∀ v, H.Adj y v → v ≠ x → F.degree v = 6) := by
  classical
  dsimp only
  let J := φ.colourMatching γ (G.deleteEdges_le _)
  let H := G.deleteEdges J.edgeSet
  have hm := φ.colourMatching_isMatching γ (G.deleteEdges_le _)
  have cover (v : V) (hv : G.degree v = 7) : v ∈ J.verts := by
    have hvx : v ≠ x := by intro h; rw [h,hx] at hv; omega
    have hvy : v ≠ y := by intro h; rw [h,hy] at hv; omega
    have hd := φ.degree_add_fanMissing e v
    simp only [hv,hvx,hvy,or_self,ite_false,Nat.add_zero] at hd
    apply φ.exists_colour_of_not_missing
    intro hmiss
    have hmem : γ ∈ φ.retainedMissing univ v := by simp [retainedMissing,hmiss]
    have hp := card_pos.mpr (show (φ.retainedMissing univ v).Nonempty from ⟨γ,hmem⟩)
    omega
  have hcap : ∀ v, H.degree v ≤ 6 :=
    fun v => degree_deleteMatching_le hm hc.max_degree_le cover v
  obtain ⟨a,ea,ha⟩ := φ.exists_colour_of_not_missing hpx
  obtain ⟨b,eb,hb⟩ := φ.exists_colour_of_not_missing hpy
  have hxa : J.Adj x a := ⟨ea,ha⟩
  have hyb : J.Adj y b := ⟨eb,hb⟩
  have hdx := degree_deleteMatching_at hm hxa
  have hdy := degree_deleteMatching_at hm hyb
  change H.degree x + 1 = G.degree x at hdx
  change H.degree y + 1 = G.degree y at hdy
  obtain ⟨F,hFH,hF,hroot⟩ := exists_rooted_obstruction_shave_colour φ hc.no_seven_colour γ
  have hFH' : F ≤ H := hFH
  obtain ⟨ex,ey,sx,sy⟩ := AuditTight.tight_host_stars hFH' hF hcap hroot (by omega)
  have hfmax (v : V) : F.degree v ≤ 6 :=
    (SimpleGraph.degree_le_of_le hFH' (v := v)).trans (hcap v)
  exact ⟨F,hFH',hF,hroot,by omega,by omega,hcap,sy,
    fun v ev hne => AuditTight.tight_other_full hF hfmax hroot.symm (by omega) (sy v ev) hne⟩

/-- On a retained stem in a 5--5 root, any remote low arm
must have the deleted colour. -/
theorem five_five_low_arm (hc : SevenCritical G)
    {x y w z : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ≠ γ) : φ.colour g = γ := by
  classical
  by_contra hg
  let J := φ.colourMatching γ (G.deleteEdges_le _)
  let H := G.deleteEdges J.edgeSet
  have retained {a b : V} (ed : (FanRoot G x y).Adj a b) (hn : φ.colour ed ≠ γ) :
      H.Adj a b := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(SimpleGraph.deleteEdges_adj.mp ed).1,?_⟩
    intro hm
    obtain ⟨ed',hc'⟩ := SimpleGraph.Subgraph.mem_edgeSet.mp hm
    exact hn hc'
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sy,fy⟩ :=
    five_five_shave hc e hx hy φ γ hpx hpy
  have eyw := retained f hf
  have hwF := fy w eyw hxw.symm
  have hwH : H.degree w = 6 := by
    have hle := SimpleGraph.degree_le_of_le hFH (v := w)
    change F.degree w ≤ H.degree w at hle
    have hu := hcap w
    change H.degree w ≤ 6 at hu
    omega
  have ewz := AuditTight.star_of_degree_eq hFH (hwF.trans hwH.symm) (retained g hg)
  obtain ⟨ψ⟩ := hF.colour_delete_edge hroot
  have hfull := tight_path_full_of_second_nonfull hF.uncolourable hroot
    (by omega) (by omega) hxw hxz hyz (sy w eyw) ewz.symm ψ
  have hsub : F ≤ G := hFH.trans (G.deleteEdges_le _)
  have hdeg := SimpleGraph.degree_le_of_le hsub (v := z)
  omega

/-- A cubic triangle attached to a 5--5 root forces its whole
stem onto the deleted common colour. -/
theorem five_five_cubic_triangle_stem (hc : SevenCritical G)
    {x y w u z : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hw : G.degree w = 7) (hu : G.degree u = 7) (hz : G.degree z = 3)
    (eyw : G.Adj y w) (ewz : G.Adj w z) (ewu : G.Adj w u) (euz : G.Adj u z)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ) :
    ∃ f : (FanRoot G x y).Adj y w, φ.colour f = γ := by
  classical
  have hxw : x ≠ w := by intro h; rw [h,hw] at hx; omega
  have hxu : x ≠ u := by intro h; rw [h,hu] at hx; omega
  have hxz : x ≠ z := by intro h; rw [h,hz] at hx; omega
  have hyu : y ≠ u := by intro h; rw [h,hu] at hy; omega
  have hyz : y ≠ z := by intro h; rw [h,hz] at hy; omega
  have f := (fanRoot_adj_of_ne eyw.symm hxw.symm eyw.ne.symm).symm
  refine ⟨f,?_⟩
  by_contra hf
  have g := fanRoot_adj_of_ne ewz hxw.symm eyw.ne.symm
  have hleg := five_five_low_arm hc e hx hy hxw hxz hyz (by omega) φ γ hpx hpy f g hf
  have j := fanRoot_adj_of_ne ewu hxw.symm eyw.ne.symm
  have l := fanRoot_adj_of_ne euz hxu.symm hyu.symm
  have hj : φ.colour j ≠ γ := fun h => φ.proper j g euz.ne (h.trans hleg.symm)
  have hg' : φ.colour g.symm = γ := (φ.symmetric g).symm.trans hleg
  have hl : φ.colour l ≠ γ := by
    intro h
    exact φ.proper l.symm g.symm ewu.ne.symm (((φ.symmetric l).symm.trans h).trans hg'.symm)
  let J := φ.colourMatching γ (G.deleteEdges_le _)
  let H := G.deleteEdges J.edgeSet
  have retained {a b : V} (ed : (FanRoot G x y).Adj a b) (hn : φ.colour ed ≠ γ) :
      H.Adj a b := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(SimpleGraph.deleteEdges_adj.mp ed).1,?_⟩
    intro hm
    obtain ⟨ed',hc'⟩ := SimpleGraph.Subgraph.mem_edgeSet.mp hm
    exact hn hc'
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sy,fy⟩ :=
    five_five_shave hc e hx hy φ γ hpx hpy
  have fF := sy w (retained f hf)
  have hwF := fy w (retained f hf) hxw.symm
  have hwH : H.degree w = 6 := by
    have hle := SimpleGraph.degree_le_of_le hFH (v := w)
    change F.degree w ≤ H.degree w at hle
    have hu' := hcap w
    change H.degree w ≤ 6 at hu'
    omega
  have jF := AuditTight.star_of_degree_eq hFH (hwF.trans hwH.symm) (retained j hj)
  obtain ⟨ψ⟩ := hF.colour_delete_edge hroot
  have huF := tight_path_full_of_second_nonfull hF.uncolourable hroot
    (by omega) (by omega) hxw hxu hyu fF jF.symm ψ
  have huH : H.degree u = 6 := by
    have hle := SimpleGraph.degree_le_of_le hFH (v := u)
    change F.degree u ≤ H.degree u at hle
    have hu' := hcap u
    change H.degree u ≤ 6 at hu'
    omega
  have lF := AuditTight.star_of_degree_eq hFH (huF.trans huH.symm) (retained l hl)
  have hpath := tight_five_path_degree_ge hF.uncolourable hroot
    (by omega) (by omega) fF jF lF hxw hxu hxz hyu hyz ewz.ne ψ
  have hsub : F ≤ G := hFH.trans (G.deleteEdges_le _)
  have hdeg := SimpleGraph.degree_le_of_le hsub (v := z)
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_five_shared_colour
#print axioms Main7A2.AuditSpecial.five_five_shave
#print axioms Main7A2.AuditSpecial.five_five_low_arm
#print axioms Main7A2.AuditSpecial.five_five_cubic_triangle_stem
