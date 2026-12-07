import Main7A2.AuditC5TwoCleanStructure
import Main7A2.TightRootFullPath
open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditTight
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2.AuditNear
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The degree sum ten root has an actual common present colour. -/
theorem near_tight_common (hc : SevenCritical G)
    {x y : V} (e : G.Adj x y) (ht : G.degree x + G.degree y = 10)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    ∃ γ : Fin 7, ¬ φ.Missing x γ ∧ ¬ φ.Missing y γ := by
  classical
  let A := φ.retainedMissing univ x
  let B := φ.retainedMissing univ y
  have ha := φ.degree_add_fanMissing e x
  have hb := φ.degree_add_fanMissing e y
  simp only [true_or,ite_true,or_true] at ha hb
  change G.degree x + A.card = 8 at ha
  change G.degree y + B.card = 8 at hb
  have hcap := card_union_le A B
  obtain ⟨γ,_,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show (A ∪ B).card < (univ : Finset (Fin 7)).card by
      simp only [card_univ,Fintype.card_fin]
      omega)
  exact ⟨γ,fun h => hn (mem_union_left B (by simp [A,retainedMissing,h])),
    fun h => hn (mem_union_right A (by simp [B,retainedMissing,h]))⟩

theorem near_tight_shave (hc : SevenCritical G)
    {x y : V} (hxy : G.Adj x y) (ht : G.degree x + G.degree y = 10)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ) :
    let J := φ.colourMatching γ (G.deleteEdges_le _)
    let H := G.deleteEdges J.edgeSet
    ∃ F ≤ H, EdgeMinimalObstruction F 6 ∧ F.Adj x y ∧
      F.degree x + 1 = G.degree x ∧ F.degree y + 1 = G.degree y ∧
      (∀ v, H.degree v ≤ 6) ∧
      (∀ z, H.Adj x z → F.Adj x z) ∧
      (∀ z, H.Adj y z → F.Adj y z) ∧
      (∀ z, H.Adj x z → z ≠ y → F.degree z = 6) ∧
      (∀ z, H.Adj y z → z ≠ x → F.degree z = 6) := by
  classical
  dsimp only
  let J := φ.colourMatching γ (G.deleteEdges_le _)
  let H := G.deleteEdges J.edgeSet
  have hm : J.IsMatching := φ.colourMatching_isMatching γ (G.deleteEdges_le _)
  have cover (v : V) (hv : G.degree v = 7) : v ∈ J.verts := by
    by_cases hvx : v = x
    · subst v
      exact φ.exists_colour_of_not_missing hpx
    by_cases hvy : v = y
    · subst v
      exact φ.exists_colour_of_not_missing hpy
    have hd := φ.degree_add_fanMissing hxy v
    simp only [hv, hvx, hvy, or_self, ite_false, Nat.add_zero] at hd
    apply φ.exists_colour_of_not_missing
    intro hmiss
    have hmem : γ ∈ φ.retainedMissing univ v := by simp [retainedMissing,hmiss]
    have hpos := Finset.card_pos.mpr (show (φ.retainedMissing univ v).Nonempty from ⟨γ,hmem⟩)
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
  obtain ⟨ex,ey,sx,sy⟩ := tight_host_stars hFH' hF hcap hroot (by omega)
  have hfmax (v : V) : F.degree v ≤ 6 :=
    (SimpleGraph.degree_le_of_le hFH' (v := v)).trans (hcap v)
  have hsum : F.degree x + F.degree y = 8 := by omega
  exact ⟨F,hFH',hF,hroot,by omega,by omega,hcap,sx,sy,
    fun z e hne => tight_other_full hF hfmax hroot hsum (sx z e) hne,
    fun z e hne => tight_other_full hF hfmax hroot.symm (by omega) (sy z e) hne⟩


/-- On a retained stem of the nonfull tight-kernel endpoint,
every actual remote arm to degree at most five must be deleted.
No hypotheses on the original degree of its middle vertex. -/
theorem near_tight_arm_colour (hc : SevenCritical G)
    {x y w z : V} (hxy : G.Adj x y)
    (ht : G.degree x + G.degree y = 10) (hy : G.degree y ≤ 6)
    (hz : G.degree z ≤ 5) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y w) (he : φ.colour e ≠ γ)
    (f : (FanRoot G x y).Adj z w) : φ.colour f = γ := by
  classical
  by_contra hf
  let J := φ.colourMatching γ (G.deleteEdges_le _)
  let H := G.deleteEdges J.edgeSet
  have retained {a b : V} (ed : (FanRoot G x y).Adj a b) (hn : φ.colour ed ≠ γ) :
      H.Adj a b := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(SimpleGraph.deleteEdges_adj.mp ed).1,?_⟩
    intro hm
    obtain ⟨ed',hc'⟩ := SimpleGraph.Subgraph.mem_edgeSet.mp hm
    exact hn hc'
  have eyw := retained e he
  have ezw := retained f hf
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sx,sy,fx,fy⟩ :=
    near_tight_shave hc hxy ht φ γ hpx hpy
  have hwF : F.degree w = 6 := fy w eyw hxw.symm
  have hwH : H.degree w = 6 := by
    have hle : F.degree w ≤ H.degree w := SimpleGraph.degree_le_of_le hFH
    have hu := hcap w
    change H.degree w ≤ 6 at hu
    omega
  have fF : F.Adj z w := (star_of_degree_eq hFH (hwF.trans hwH.symm) ezw.symm).symm
  obtain ⟨ψ⟩ := hF.colour_delete_edge hroot
  have hpath := tight_path_full_of_second_nonfull hF.uncolourable hroot
    (by omega : F.degree x + F.degree y = 6+2) (by omega : F.degree y < 6)
    hxw hxz hyz (sy w eyw) fF ψ
  have hsub : F ≤ G := hFH.trans (G.deleteEdges_le _)
  have hdeg : F.degree z ≤ G.degree z := SimpleGraph.degree_le_of_le hsub
  omega

/-- Any other <=5 neighbour of either root uses the common colour. -/
theorem near_tight_low_stem (hc : SevenCritical G)
    {x y w : V} (hxy : G.Adj x y) (ht : G.degree x + G.degree y = 10)
    (hw : G.degree w ≤ 5) (hxw : x ≠ w)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y w) : φ.colour e = γ := by
  classical
  by_contra hn
  let J := φ.colourMatching γ (G.deleteEdges_le _)
  let H := G.deleteEdges J.edgeSet
  have he : H.Adj y w := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(SimpleGraph.deleteEdges_adj.mp e).1,?_⟩
    intro hm
    obtain ⟨f,hf⟩ := SimpleGraph.Subgraph.mem_edgeSet.mp hm
    exact hn hf
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sx,sy,fx,fy⟩ :=
    near_tight_shave hc hxy ht φ γ hpx hpy
  have hf := fy w he hxw.symm
  have hsub : F ≤ G := hFH.trans (G.deleteEdges_le _)
  have hdeg : F.degree w ≤ G.degree w := SimpleGraph.degree_le_of_le hsub
  omega

/-- A retained six stem cannot present the common colour. -/
theorem near_tight_six_stem_missing (hc : SevenCritical G)
    {x y w : V} (hxy : G.Adj x y) (ht : G.degree x + G.degree y = 10)
    (hw : G.degree w = 6) (hxw : x ≠ w)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y w) (he : φ.colour e ≠ γ) : φ.Missing w γ := by
  classical
  let J := φ.colourMatching γ (G.deleteEdges_le _)
  let H := G.deleteEdges J.edgeSet
  have hys : H.Adj y w := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(SimpleGraph.deleteEdges_adj.mp e).1,?_⟩
    intro hm
    obtain ⟨f,hf⟩ := SimpleGraph.Subgraph.mem_edgeSet.mp hm
    exact he hf
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sx,sy,fx,fy⟩ :=
    near_tight_shave hc hxy ht φ γ hpx hpy
  have hf := fy w hys hxw.symm
  have hle : F.degree w ≤ H.degree w := SimpleGraph.degree_le_of_le hFH
  by_contra hp
  obtain ⟨u,eu,hu⟩ := φ.exists_colour_of_not_missing hp
  have hj : J.Adj w u := ⟨eu,hu⟩
  have hd := degree_deleteMatching_at
    (φ.colourMatching_isMatching γ (G.deleteEdges_le _)) hj
  change H.degree w + 1 = G.degree w at hd
  omega

end Main7A2.AuditNear
#print axioms Main7A2.AuditNear.near_tight_common
#print axioms Main7A2.AuditNear.near_tight_shave
#print axioms Main7A2.AuditNear.near_tight_arm_colour
#print axioms Main7A2.AuditNear.near_tight_low_stem
#print axioms Main7A2.AuditNear.near_tight_six_stem_missing
