import Main7A2.AuditPureCubicReceivers

open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a physical tight 3--6 root, the two present colours of x
are exactly the missing colours of y. -/
theorem tight_cubic_six_palette (hc : SevenCritical G) {x y : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 6)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    ∀ c : Fin 7, φ.Missing y c ↔ ¬ φ.Missing x c := by
  classical
  let A := φ.retainedMissing univ x
  let B := φ.retainedMissing univ y
  have ha := φ.degree_add_fanMissing hxy x
  have hb := φ.degree_add_fanMissing hxy y
  simp only [hx,true_or,ite_true] at ha
  simp only [hy,or_true,ite_true] at hb
  change 3 + A.card = 8 at ha
  change 6 + B.card = 8 at hb
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro c hca hcb
    exact hc.no_seven_colour ⟨φ.restoreEdge c (by simpa [A,retainedMissing] using hca)
      (by simpa [B,retainedMissing] using hcb)⟩
  have hU : A ∪ B = univ := by
    apply Finset.eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint hdis,card_univ,Fintype.card_fin]
    omega
  intro c
  have hcU : c ∈ A ∪ B := by rw [hU]; exact mem_univ _
  have hmA : c ∈ A ↔ φ.Missing x c := by simp [A,retainedMissing]
  have hmB : c ∈ B ↔ φ.Missing y c := by simp [B,retainedMissing]
  rw [← hmA,← hmB]
  exact ⟨fun hB hA => Finset.disjoint_left.mp hdis hA hB,
    fun hn => (mem_union.mp hcU).resolve_left hn⟩

/-- A real 3--6 root can be shaved to a real 2--6 tight kernel
by either colour missing at its six-degree endpoint. -/
theorem cubic_six_shave (hc : SevenCritical G) {x y : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 6)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hmy : φ.Missing y γ) :
    let J := φ.colourMatching γ (G.deleteEdges_le _)
    let H := G.deleteEdges J.edgeSet
    ∃ F ≤ H, EdgeMinimalObstruction F 6 ∧ F.Adj x y ∧
      F.degree x = 2 ∧ F.degree y = 6 ∧
      (∀ v, H.degree v ≤ 6) ∧
      (∀ z, H.Adj y z → F.Adj y z) ∧
      (∀ z, H.Adj y z → z ≠ x → F.degree z = 6) := by
  classical
  dsimp only
  let J := φ.colourMatching γ (G.deleteEdges_le _)
  let H := G.deleteEdges J.edgeSet
  have hpx := (tight_cubic_six_palette hc hxy hx hy φ γ).1 hmy
  have hm : J.IsMatching := φ.colourMatching_isMatching γ (G.deleteEdges_le _)
  have cover (v : V) (hv : G.degree v = 7) : v ∈ J.verts := by
    have hvx : v ≠ x := by intro h; subst v; omega
    have hvy : v ≠ y := by intro h; subst v; omega
    have hd := φ.degree_add_fanMissing hxy v
    simp only [hv,hvx,hvy,or_self,ite_false,Nat.add_zero] at hd
    apply φ.exists_colour_of_not_missing
    intro hmiss
    have hmem : γ ∈ φ.retainedMissing univ v := by simp [retainedMissing,hmiss]
    have hp := Finset.card_pos.mpr (show (φ.retainedMissing univ v).Nonempty from ⟨γ,hmem⟩)
    omega
  have hcap : ∀ v, H.degree v ≤ 6 :=
    fun v => degree_deleteMatching_le hm hc.max_degree_le cover v
  obtain ⟨a,ea,ha⟩ := φ.exists_colour_of_not_missing hpx
  have hxa : J.Adj x a := ⟨ea,ha⟩
  have hdx := degree_deleteMatching_at hm hxa
  change H.degree x + 1 = G.degree x at hdx
  have hHx : H.degree x = 2 := by omega
  have hsame : H.neighborFinset y = G.neighborFinset y := by
    ext z
    rw [SimpleGraph.mem_neighborFinset,SimpleGraph.mem_neighborFinset]
    change (G.deleteEdges J.edgeSet).Adj y z ↔ G.Adj y z
    constructor
    · exact fun h => (SimpleGraph.deleteEdges_adj.mp h).1
    · intro h
      apply SimpleGraph.deleteEdges_adj.mpr
      refine ⟨h,?_⟩
      intro hm'
      obtain ⟨e,he⟩ := SimpleGraph.Subgraph.mem_edgeSet.mp hm'
      exact hmy e he
  have hHy : H.degree y = 6 := by
    have he := congrArg Finset.card hsame
    rw [SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.card_neighborFinset_eq_degree,hy] at he
    exact he
  obtain ⟨F,hFH,hF,hroot⟩ := exists_rooted_obstruction_shave_colour φ hc.no_seven_colour γ
  have hFH' : F ≤ H := hFH
  obtain ⟨ex,ey,sx,sy⟩ := AuditTight.tight_host_stars hFH' hF hcap hroot (by omega)
  have hfmax (v : V) : F.degree v ≤ 6 :=
    (SimpleGraph.degree_le_of_le hFH' (v := v)).trans (hcap v)
  have hsum : F.degree y + F.degree x = 8 := by omega
  exact ⟨F,hFH',hF,hroot,by omega,by omega,hcap,sy,
    fun z e hne => AuditTight.tight_other_full hF hfmax hroot.symm hsum (sy z e) hne⟩

/-- Every remote low arm is forced to use each of the two colours
missing at the six-degree root. -/
theorem cubic_six_arm_colour (hc : SevenCritical G) {x y w z : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 6)
    (hz : G.degree z ≤ 4) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hmy : φ.Missing y γ)
    (e : (FanRoot G x y).Adj y w) (f : (FanRoot G x y).Adj z w) :
    φ.colour f = γ := by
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
  have eyw := retained e (hmy e)
  have ezw := retained f hf
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sy,fy⟩ :=
    cubic_six_shave hc hxy hx hy φ γ hmy
  have hwF : F.degree w = 6 := fy w eyw hxw.symm
  have hwH : H.degree w = 6 := by
    have hle : F.degree w ≤ H.degree w := SimpleGraph.degree_le_of_le hFH
    have hu := hcap w
    change H.degree w ≤ 6 at hu
    omega
  have fF : F.Adj z w := (AuditTight.star_of_degree_eq hFH (hwF.trans hwH.symm) ezw.symm).symm
  have hpath := AuditBetaPath.tight_path_degree hF hroot hdx hdy hxw hxz hyz (sy w eyw) fF
  have hsub : F ≤ G := hFH.trans (G.deleteEdges_le _)
  have hdeg : F.degree z ≤ G.degree z := SimpleGraph.degree_le_of_le hsub
  omega

/-- In the original graph a cubic--six tight root has no remote
three- or four-degree endpoint on an actual four-vertex path. -/
theorem cubic_six_no_remote_low (hc : SevenCritical G) {x y w z : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 6)
    (hz : G.degree z ≤ 4) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (eyw : G.Adj y w) (ezw : G.Adj z w) : False := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour hxy
  let B := φ.retainedMissing univ y
  have hb := φ.degree_add_fanMissing hxy y
  simp only [hy,or_true,ite_true] at hb
  change 6 + B.card = 8 at hb
  have hB : B.card = 2 := by omega
  obtain ⟨p,q,hpq,hB'⟩ := Finset.card_eq_two.mp hB
  have hp : φ.Missing y p := by
    have hm : p ∈ B := by rw [hB']; simp
    exact (Finset.mem_filter.mp hm).2
  have hq : φ.Missing y q := by
    have hm : q ∈ B := by rw [hB']; simp
    exact (Finset.mem_filter.mp hm).2
  have e : (FanRoot G x y).Adj y w :=
    (fanRoot_adj_of_ne eyw.symm hxw.symm eyw.ne.symm).symm
  have f : (FanRoot G x y).Adj z w := fanRoot_adj_of_ne ezw hxz.symm hyz.symm
  exact hpq ((cubic_six_arm_colour hc hxy hx hy hz hxw hxz hyz φ p hp e f).symm.trans
    (cubic_six_arm_colour hc hxy hx hy hz hxw hxz hyz φ q hq e f))

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.tight_cubic_six_palette
#print axioms Main7A2.AuditSpecial.cubic_six_shave
#print axioms Main7A2.AuditSpecial.cubic_six_arm_colour
#print axioms Main7A2.AuditSpecial.cubic_six_no_remote_low
