import Main7.FanAdjacency

open Finset
open Main7 Main7.ProperEdgeColouring

noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

namespace Main7A2.AuditTight

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {F H G : SimpleGraph V} {k : ℕ}
variable [DecidableRel F.Adj] [DecidableRel H.Adj]

/-- Equal physical degrees under edge inclusion imply equal stars.
Inherited from the historical FullStar argument, now with arbitrary degree. -/
theorem star_of_degree_eq (hFH : F ≤ H) {v w : V}
    (heq : F.degree v = H.degree v) (hvw : H.Adj v w) : F.Adj v w := by
  classical
  have hsub : F.neighborFinset v ⊆ H.neighborFinset v := by
    intro z hz
    exact (H.mem_neighborFinset v z).mpr (hFH ((F.mem_neighborFinset v z).mp hz))
  have hsame : F.neighborFinset v = H.neighborFinset v := by
    apply Finset.eq_of_subset_of_card_le hsub
    simp only [SimpleGraph.card_neighborFinset_eq_degree, heq, le_refl]
  apply (F.mem_neighborFinset v w).mp
  rw [hsame]
  exact (H.mem_neighborFinset v w).mpr hvw

/-- An actual tight edge forces every other neighbour of its first
endpoint to be full in the same edge-minimal obstruction. -/
theorem tight_other_full (hF : EdgeMinimalObstruction F k)
    (hcap : ∀ v, F.degree v ≤ k) {x y z : V}
    (hxy : F.Adj x y) (ht : F.degree x + F.degree y = k + 2)
    (hxz : F.Adj x z) (hzy : z ≠ y) : F.degree z = k := by
  classical
  let A := (F.neighborFinset x).filter (fun u => F.degree u = k ∧ u ≠ y)
  let B := (F.neighborFinset x).erase y
  have hsub : A ⊆ B := by
    intro u hu
    obtain ⟨hu,hdeg,hne⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_erase.mpr ⟨hne,hu⟩
  have hval := hF.vizing_adjacency hcap hxy
  change k + 1 ≤ F.degree y + A.card at hval
  have hy : y ∈ F.neighborFinset x := (F.mem_neighborFinset x y).mpr hxy
  have hb := Finset.card_erase_add_one hy
  change B.card + 1 = _ at hb
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hb
  have he : A = B := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hz : z ∈ B := Finset.mem_erase.mpr ⟨hzy,(F.mem_neighborFinset x z).mpr hxz⟩
  rw [← he] at hz
  exact (Finset.mem_filter.mp hz).2.1

/-- If a physical host has a tight root edge, any contained actual
edge-minimal obstruction retaining that root must retain both stars. -/
theorem tight_host_stars (hFH : F ≤ H) (hF : EdgeMinimalObstruction F k)
    (hcap : ∀ v, H.degree v ≤ k) {x y : V}
    (hxy : F.Adj x y) (ht : H.degree x + H.degree y = k + 2) :
    F.degree x = H.degree x ∧ F.degree y = H.degree y ∧
    (∀ z, H.Adj x z → F.Adj x z) ∧
    (∀ z, H.Adj y z → F.Adj y z) := by
  classical
  have hsum := hF.adj_degree_sum_ge hxy
  have hx : F.degree x ≤ H.degree x := SimpleGraph.degree_le_of_le hFH
  have hy : F.degree y ≤ H.degree y := SimpleGraph.degree_le_of_le hFH
  have ex : F.degree x = H.degree x := by omega
  have ey : F.degree y = H.degree y := by omega
  exact ⟨ex,ey,fun _ e => star_of_degree_eq hFH ex e,
    fun _ e => star_of_degree_eq hFH ey e⟩

variable [DecidableRel G.Adj]

/-- Tight projection in a real seven-colour root table: delete an
actual colour present at both roots. No density theorem is needed. -/
theorem cubic_full_shave (hc : SevenCritical G)
    {x y : V} (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ) :
    let J := φ.colourMatching γ (G.deleteEdges_le _)
    let H := G.deleteEdges J.edgeSet
    ∃ F ≤ H, EdgeMinimalObstruction F 6 ∧ F.Adj x y ∧
      F.degree x = 2 ∧ F.degree y = 6 ∧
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
      omega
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
  have hHx : H.degree x = 2 := by omega
  have hHy : H.degree y = 6 := by omega
  obtain ⟨F,hFH,hF,hroot⟩ := exists_rooted_obstruction_shave_colour φ hc.no_seven_colour γ
  have hFH' : F ≤ H := hFH
  obtain ⟨ex,ey,sx,sy⟩ := tight_host_stars hFH' hF hcap hroot (by omega)
  have hfmax (v : V) : F.degree v ≤ 6 :=
    (SimpleGraph.degree_le_of_le hFH' (v := v)).trans (hcap v)
  have hsum : F.degree x + F.degree y = 8 := by omega
  exact ⟨F,hFH',hF,hroot,by omega,by omega,hcap,sx,sy,
    fun z e hne => tight_other_full hF hfmax hroot hsum (sx z e) hne,
    fun z e hne => tight_other_full hF hfmax hroot.symm (by omega) (sy z e) hne⟩

/-- An original six-vertex joined to the full root by a nondeleted
stem must miss the deleted colour. This is the key receiver projection. -/
theorem six_stem_missing (hc : SevenCritical G) {x y s : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s = 6)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y s) (he : φ.colour e ≠ γ) :
    φ.Missing s γ := by
  classical
  let J := φ.colourMatching γ (G.deleteEdges_le _)
  let H := G.deleteEdges J.edgeSet
  have hys : H.Adj y s := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(SimpleGraph.deleteEdges_adj.mp e).1,?_⟩
    intro hm
    obtain ⟨f,hf⟩ := SimpleGraph.Subgraph.mem_edgeSet.mp hm
    exact he hf
  have hsx : s ≠ x := by intro h; subst s; omega
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sx,sy,fx,fy⟩ :=
    cubic_full_shave hc hxy hx hy φ γ hpx hpy
  have hf : F.degree s = 6 := fy s hys hsx
  have hle : F.degree s ≤ H.degree s := SimpleGraph.degree_le_of_le hFH
  by_contra hp
  obtain ⟨w,ew,hw⟩ := φ.exists_colour_of_not_missing hp
  have hj : J.Adj s w := ⟨ew,hw⟩
  have hd := degree_deleteMatching_at
    (φ.colourMatching_isMatching γ (G.deleteEdges_le _)) hj
  change H.degree s + 1 = G.degree s at hd
  omega

end Main7A2.AuditTight

#print axioms Main7A2.AuditTight.star_of_degree_eq
#print axioms Main7A2.AuditTight.tight_other_full
#print axioms Main7A2.AuditTight.tight_host_stars
#print axioms Main7A2.AuditTight.cubic_full_shave
#print axioms Main7A2.AuditTight.six_stem_missing
