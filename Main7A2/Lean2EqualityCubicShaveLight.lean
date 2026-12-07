import Main7A2.Lean2EqualityPhysicalLight
import Main7A2.AuditRemoteLowArm

/-! Light compilation entry for existing MAIN7 proofs, not a new
independent mathematical discovery. Exact proof bodies inherited from
CollabLMZCubicShave, CollabLMZCubicLocks, R79CSixDensityLocal, and
lean1's Lean1SharedCubicShave/Lean1PureCubicLargeClosed.
The pure terminal takes cover and loose-row explicitly, as supplied by
the already checked equality shape. No old sources are modified. -/

open Main7 Finset Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000

namespace Main7A2.Lean2Equality.Physical
open Main7A2.AuditTight
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The public six-critical contract entails actual edge minimality. -/
theorem edge_minimal (hc : SixCritical G) : EdgeMinimalObstruction G 6 := by
  refine ⟨hc.no_six_colour,?_⟩
  intro J hJ
  have hback : ¬ G ≤ J := not_le_of_gt hJ
  change ¬ (∀ ⦃v w : V⦄, G.Adj v w → J.Adj v w) at hback
  push Not at hback
  obtain ⟨v,w,e,hn⟩ := hback
  apply (hc.edge_deletion_six_colour e).mono
  intro a b hab
  refine SimpleGraph.deleteEdges_adj.mpr ⟨hJ.le hab,?_⟩
  intro h
  have he := Set.mem_singleton_iff.mp h
  rcases (Sym2.mk_eq_mk_iff (p := (a,b)) (q := (v,w))).mp he with h | h
  · have ha : a=v := congrArg Prod.fst h
    have hb : b=w := congrArg Prod.snd h
    exact hn (ha ▸ hb ▸ hab)
  · have ha : a=w := congrArg Prod.fst h
    have hb : b=v := congrArg Prod.snd h
    exact hn (ha ▸ hb ▸ hab.symm)


/-- Six-colour instance of the actual rooted colour-shave mechanism. -/
theorem six_cubic_shave (hc : SixCritical G)
    {x y : V} (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 6)
    (φ : ProperEdgeColouring (FanRoot G x y) 6) (γ : Fin 6)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ) :
    let J := φ.colourMatching γ (G.deleteEdges_le _)
    let H := G.deleteEdges J.edgeSet
    ∃ F ≤ H, EdgeMinimalObstruction F 5 ∧ F.Adj x y ∧
      F.degree x = 2 ∧ F.degree y = 5 ∧
      (∀ v, H.degree v ≤ 5) ∧
      (∀ z, H.Adj x z → F.Adj x z) ∧
      (∀ z, H.Adj y z → F.Adj y z) ∧
      (∀ z, H.Adj x z → z ≠ y → F.degree z = 5) ∧
      (∀ z, H.Adj y z → z ≠ x → F.degree z = 5) := by
  classical
  dsimp only
  let J := φ.colourMatching γ (G.deleteEdges_le _)
  let H := G.deleteEdges J.edgeSet
  have hm : J.IsMatching := φ.colourMatching_isMatching γ (G.deleteEdges_le _)
  have cover (v : V) (hv : G.degree v = 6) : v ∈ J.verts := by
    by_cases hvx : v = x
    · subst v
      omega
    by_cases hvy : v = y
    · subst v
      exact φ.exists_colour_of_not_missing hpy
    have hd := φ.degree_add_fanMissing hxy v
    simp only [hv,hvx,hvy,or_self,ite_false,Nat.add_zero] at hd
    apply φ.exists_colour_of_not_missing
    intro hmiss
    have hmem : γ ∈ φ.retainedMissing univ v := by simp [retainedMissing,hmiss]
    have hpos := card_pos.mpr (show (φ.retainedMissing univ v).Nonempty from ⟨γ,hmem⟩)
    omega
  have hcap : ∀ v, H.degree v ≤ 5 :=
    fun v => degree_deleteMatching_le hm hc.degree_le_six cover v
  obtain ⟨a,ea,ha⟩ := φ.exists_colour_of_not_missing hpx
  obtain ⟨b,eb,hb⟩ := φ.exists_colour_of_not_missing hpy
  have hxa : J.Adj x a := ⟨ea,ha⟩
  have hyb : J.Adj y b := ⟨eb,hb⟩
  have hdx := degree_deleteMatching_at hm hxa
  have hdy := degree_deleteMatching_at hm hyb
  change H.degree x + 1 = G.degree x at hdx
  change H.degree y + 1 = G.degree y at hdy
  have hHx : H.degree x = 2 := by omega
  have hHy : H.degree y = 5 := by omega
  obtain ⟨F,hFH,hF,hroot⟩ := exists_rooted_obstruction_shave_colour φ hc.no_six_colour γ
  have hFH' : F ≤ H := hFH
  obtain ⟨ex,ey,sx,sy⟩ := tight_host_stars hFH' hF hcap hroot (by omega)
  have hfmax (v : V) : F.degree v ≤ 5 :=
    (SimpleGraph.degree_le_of_le hFH' (v := v)).trans (hcap v)
  have hsum : F.degree x + F.degree y = 7 := by omega
  exact ⟨F,hFH',hF,hroot,by omega,by omega,hcap,sx,sy,
    fun z e hne => tight_other_full hF hfmax hroot hsum (sx z e) hne,
    fun z e hne => tight_other_full hF hfmax hroot.symm (by omega) (sy z e) hne⟩

/-- LMZ Lemma 2.3 Claim 1, second low neighbour at the full root. -/
theorem six_cubic_second_low_colour (hc : SixCritical G)
    {x y s : V} (e : G.Adj x y) (dx : G.degree x = 3) (dy : G.degree y = 6)
    (ds : G.degree s ≤ 4) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 6) (γ : Fin 6)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (l : (FanRoot G x y).Adj y s) : φ.colour l = γ := by
  classical
  by_contra hn
  let J := φ.colourMatching γ (G.deleteEdges_le _)
  let H := G.deleteEdges J.edgeSet
  have hys : H.Adj y s := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(SimpleGraph.deleteEdges_adj.mp l).1,?_⟩
    intro hm
    obtain ⟨f,hf⟩ := SimpleGraph.Subgraph.mem_edgeSet.mp hm
    exact hn hf
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sx,sy,fx,fy⟩ :=
    six_cubic_shave hc e dx dy φ γ hpx hpy
  have hs := fy s hys hsx
  have hle : F.degree s ≤ G.degree s :=
    SimpleGraph.degree_le_of_le (hFH.trans (G.deleteEdges_le _))
  omega


theorem six_cubic_palette_of (hc : SixCritical G)
    {x y : V} (e : G.Adj x y) (dx : G.degree x=3) (dy : G.degree y=6)
    (φ : ProperEdgeColouring (FanRoot G x y) 6) {b r : Fin 6}
    (hb : φ.Missing y b) (hrx : ¬ φ.Missing x r) (hry : ¬ φ.Missing y r) :
    b≠r ∧ (∀ c, φ.Missing y c ↔ c=b) ∧
      (∀ c, φ.Missing x c ↔ c≠b ∧ c≠r) := by
  classical
  have hbr : b≠r := fun h => hry (h ▸ hb)
  have hbx : ¬ φ.Missing x b := fun h => hc.no_six_colour ⟨φ.restoreEdge b h hb⟩
  have hy := φ.degree_add_fanMissing e y
  simp only [dy,or_true,ite_true] at hy
  have hx := φ.degree_add_fanMissing e x
  simp only [dx,true_or,ite_true] at hx
  let A := φ.retainedMissing univ x
  let B := ((univ : Finset (Fin 6)).erase b).erase r
  have hA : A.card=4 := by change 3+A.card=7 at hx; omega
  have hB : B.card=4 := by
    unfold B
    rw [card_erase_of_mem (mem_erase.mpr ⟨hbr.symm,mem_univ _⟩),card_erase_of_mem (mem_univ b)]
    decide
  have hsub : A⊆B := by
    intro c h
    have hm := (mem_filter.mp h).2
    exact mem_erase.mpr ⟨fun he => hrx (he ▸ hm),mem_erase.mpr ⟨fun he => hbx (he ▸ hm),mem_univ _⟩⟩
  have he := eq_of_subset_of_card_le hsub (by omega)
  refine ⟨hbr,?_,?_⟩
  · intro c
    constructor
    · intro h
      exact card_le_one.mp (show (φ.retainedMissing univ y).card≤1 by omega) c
        (mem_filter.mpr ⟨mem_univ _,h⟩) b (mem_filter.mpr ⟨mem_univ _,hb⟩)
    · intro h
      exact h.symm ▸ hb
  · intro c
    have hm : c∈A ↔ φ.Missing x c := by simp [A,retainedMissing]
    rw [← hm,he]
    simp [B,and_comm]

theorem six_cubic_palette (hc : SixCritical G)
    {x y : V} (e : G.Adj x y) (dx : G.degree x=3) (dy : G.degree y=6)
    (φ : ProperEdgeColouring (FanRoot G x y) 6) :
    ∃ b r : Fin 6, b≠r ∧ (∀ c, φ.Missing y c ↔ c=b) ∧
      (∀ c, φ.Missing x c ↔ c≠b ∧ c≠r) := by
  classical
  have hy := φ.degree_add_fanMissing e y
  simp only [dy,or_true,ite_true] at hy
  obtain ⟨b,hb⟩ := card_pos.mp (show 0<(φ.retainedMissing univ y).card by omega)
  have hb' := (mem_filter.mp hb).2
  have hbx : ¬ φ.Missing x b := fun h => hc.no_six_colour ⟨φ.restoreEdge b h hb'⟩
  let A := (univ : Finset (Fin 6)) \ φ.retainedMissing univ x
  have hx := φ.degree_add_fanMissing e x
  simp only [dx,true_or,ite_true] at hx
  have hA : A.card=2 := by
    unfold A
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨r,hr,hrb⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b}:Finset (Fin 6)).card<A.card by simp [hA])
  have hrx : ¬ φ.Missing x r := fun h => (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hry : ¬ φ.Missing y r := by
    intro h
    have he := card_le_one.mp (show (φ.retainedMissing univ y).card≤1 by omega) r
      (mem_filter.mpr ⟨mem_univ _,h⟩) b hb
    exact hrb (by simp [he])
  exact ⟨b,r,six_cubic_palette_of hc e dx dy φ hb' hrx hry⟩


/-- Six-colour specialization of the existing seven-colour remote arm.
The five-critical shaved obstruction forces remote degree at least four. -/
theorem lean1_six_remote_cubic_arm (hc : SixCritical G)
    {x y w z : V} (hxy : G.Adj x y) (hx : G.degree x=3) (hy : G.degree y=6)
    (hz : G.degree z≤3) (hxw : x≠w) (hxz : x≠z) (hyz : y≠z)
    (φ : ProperEdgeColouring (FanRoot G x y) 6) (γ : Fin 6)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y w) (he : φ.colour e≠γ)
    (f : (FanRoot G x y).Adj z w) : φ.colour f=γ := by
  classical
  by_contra hf
  let J := φ.colourMatching γ (G.deleteEdges_le _)
  let H := G.deleteEdges J.edgeSet
  have retained {a b : V} (ed : (FanRoot G x y).Adj a b) (hn : φ.colour ed≠γ) :
      H.Adj a b := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(SimpleGraph.deleteEdges_adj.mp ed).1,?_⟩
    intro hm
    obtain ⟨ed',hc'⟩ := SimpleGraph.Subgraph.mem_edgeSet.mp hm
    exact hn hc'
  have eyw := retained e he
  have ezw := retained f hf
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sx,sy,fx,fy⟩ :=
    six_cubic_shave hc hxy hx hy φ γ hpx hpy
  have hwF : F.degree w=5 := fy w eyw hxw.symm
  have hwH : H.degree w=5 := by
    have hle : F.degree w≤H.degree w := SimpleGraph.degree_le_of_le hFH
    have hu := hcap w
    change H.degree w≤5 at hu
    omega
  have fF : F.Adj z w := (star_of_degree_eq hFH (hwF.trans hwH.symm) ezw.symm).symm
  have hpath := Main7A2.AuditBetaPath.tight_path_degree hF hroot hdx hdy
    hxw hxz hyz (sy w eyw) fF
  have hsub : F≤G := hFH.trans (G.deleteEdges_le _)
  have hdeg : F.degree z≤G.degree z := SimpleGraph.degree_le_of_le hsub
  omega

/-- A full centre shared by two cubics has no triangle with either cubic
and another full neighbour. The proof uses an actual root deletion. -/
theorem lean1_shared_no_triangle (hc : SixCritical G)
    {x y z w : V} (hx : G.degree x=3) (hy : G.degree y=6)
    (hz : G.degree z=3) (hw : G.degree w=6) (hxz : x≠z)
    (e : G.Adj x y) (l : G.Adj y z) (g : G.Adj y w)
    (f : G.Adj z w) : False := by
  classical
  obtain ⟨φ⟩ := (edge_minimal hc).colour_delete_edge e
  obtain ⟨b,r,hbr,hmy,hmx⟩ := six_cubic_palette hc e hx hy φ
  have hrx : ¬ φ.Missing x r := fun h => ((hmx r).1 h).2 rfl
  have hry : ¬ φ.Missing y r := fun h => hbr ((hmy r).1 h).symm
  have hxw : x≠w := by intro h; rw [h,hw] at hx; omega
  have l' : (FanRoot G x y).Adj y z :=
    (fanRoot_adj_of_ne l.symm hxz.symm l.ne.symm).symm
  have g' : (FanRoot G x y).Adj y w :=
    (fanRoot_adj_of_ne g.symm hxw.symm g.ne.symm).symm
  have f' : (FanRoot G x y).Adj z w :=
    fanRoot_adj_of_ne f hxz.symm l.ne.symm
  have hl := six_cubic_second_low_colour hc e hx hy (show G.degree z≤4 by omega)
    hxz.symm φ r hrx hry l'
  have hg : φ.colour g'≠r := fun h => φ.proper g' l' f.ne.symm (h.trans hl.symm)
  have hf := lean1_six_remote_cubic_arm hc e hx hy (show G.degree z≤3 by omega)
    hxw hxz l.ne φ r hrx hry g' hg f'
  exact φ.proper l'.symm f' g.ne ((φ.symmetric l'.symm).trans (hl.trans hf.symm))

/-- A shared full support in a graph with at most five cubics forces a
full vertex without cubic neighbours, using only the already established
tight-shave mechanism and matching injectivity. -/
theorem lean1_shared_cubic_clean (hc : SixCritical G)
    {x y z : V} (hx : G.degree x=3) (hy : G.degree y=6)
    (hz : G.degree z=3) (hxz : x≠z)
    (e : G.Adj x y) (l : G.Adj y z)
    (h3 : (layer G 3).card≤5)
    (cover : ∀ w, G.degree w=6 → ∃ t, G.degree t=3 ∧ G.Adj t w) : False := by
  classical
  obtain ⟨φ⟩ := (edge_minimal hc).colour_delete_edge e
  obtain ⟨b,r,hbr,hmy,hmx⟩ := six_cubic_palette hc e hx hy φ
  have hrx : ¬ φ.Missing x r := fun h => ((hmx r).1 h).2 rfl
  have hry : ¬ φ.Missing y r := fun h => hbr ((hmy r).1 h).symm
  let J := φ.colourMatching r (G.deleteEdges_le _)
  have hm : J.IsMatching := φ.colourMatching_isMatching r (G.deleteEdges_le _)
  have l' : (FanRoot G x y).Adj y z :=
    (fanRoot_adj_of_ne l.symm hxz.symm l.ne.symm).symm
  have hl := six_cubic_second_low_colour hc e hx hy (show G.degree z≤4 by omega)
    hxz.symm φ r hrx hry l'
  let R := (G.neighborFinset y).filter (fun w => G.degree w=6)
  let C := ((layer G 3).erase x).erase z
  have hR : 4≤R.card := by
    have hv := (edge_minimal hc).vizing_adjacency hc.degree_le_six e.symm
    have hs : (G.neighborFinset y).filter (fun w => G.degree w=6 ∧ w≠x)⊆R := by
      intro w hw
      exact mem_filter.mpr ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2.1⟩
    have hh := card_le_card hs
    omega
  have hxC := (mem_layer G x 3).2 hx
  have hzC := (mem_layer G z 3).2 hz
  have hz' : z∈(layer G 3).erase x := mem_erase.mpr ⟨hxz.symm,hzC⟩
  have hC : C.card+2=(layer G 3).card := by
    have h1 := card_erase_add_one hxC
    have h2 := card_erase_add_one hz'
    change C.card+1=((layer G 3).erase x).card at h2
    omega
  have hchoose (w : V) (hw : w∈R) : ∃ t∈C, J.Adj t w := by
    have hw6 := (mem_filter.mp hw).2
    have g := (G.mem_neighborFinset y w).1 (mem_filter.mp hw).1
    obtain ⟨t,ht,ft⟩ := cover w hw6
    have htx : t≠x := by
      intro h
      subst t
      exact lean1_shared_no_triangle hc hz hy hx hw6 hxz.symm l.symm e.symm g ft
    have htz : t≠z := by
      intro h
      subst t
      exact lean1_shared_no_triangle hc hx hy hz hw6 hxz e l g ft
    have hty : t≠y := by intro h; rw [h,hy] at ht; omega
    have hxw : x≠w := by intro h; rw [h,hw6] at hx; omega
    have g' : (FanRoot G x y).Adj y w :=
      (fanRoot_adj_of_ne g.symm hxw.symm g.ne.symm).symm
    have f' : (FanRoot G x y).Adj t w := fanRoot_adj_of_ne ft htx hty
    have hwz : w≠z := by intro h; rw [h,hz] at hw6; omega
    have hg : φ.colour g'≠r := fun h => φ.proper g' l' hwz (h.trans hl.symm)
    have hf := lean1_six_remote_cubic_arm hc e hx hy (show G.degree t≤3 by omega)
      hxw htx.symm hty.symm φ r hrx hry g' hg f'
    exact ⟨t,mem_erase.mpr ⟨htz,mem_erase.mpr ⟨htx,(mem_layer G t 3).2 ht⟩⟩,⟨f',hf⟩⟩
  let g (w : V) : V := if hw : w∈R then (hchoose w hw).choose else x
  have hg (w : V) (hw : w∈R) : g w∈C ∧ J.Adj (g w) w := by
    simp only [g,dif_pos hw]
    exact (hchoose w hw).choose_spec
  have hcard : R.card≤C.card := by
    refine card_le_card_of_injOn g (fun w hw => (hg w hw).1) ?_
    intro w hw v hv h
    exact hm.eq_of_adj_left (hg w hw).2 (h.symm ▸ (hg v hv).2)
  omega


/-- All-loose, no-quartic bad density hosts with three to five cubics
and no clean full vertices are impossible. This avoids enumeration of
the 16- and 18-vertex saturated pure cubic profiles. -/
theorem lean1_pure_cubic_bad_impossible (hc : SixCritical G)
    (hloose : ∀ a, G.degree a=3 → (fullRow G a).card=3)
    (cover : ∀ w, G.degree w=6 → ∃ t, G.degree t=3 ∧ G.Adj t w)
    (h3lo : 3≤(layer G 3).card) (h3hi : (layer G 3).card≤5)
    (hq : (layer G 6).card≤2*(layer G 3).card+2) : False := by
  classical
  let D := layer G 3
  let Q := layer G 6
  let R (a : V) := (G.neighborFinset a).filter (fun w => G.degree w=6)
  have hrow (a : V) (ha : a∈D) : (R a).card=3 :=
    hloose a ((mem_layer G a 3).1 ha)
  have hshare : ∃ x y z : V, G.degree x=3 ∧ G.degree y=6 ∧
      G.degree z=3 ∧ x≠z ∧ G.Adj x y ∧ G.Adj y z := by
    by_contra hn
    have hdis : (↑D : Set V).PairwiseDisjoint R := by
      intro x hx z hz hne
      apply disjoint_left.mpr
      intro y hxy hzy
      have ex := (G.mem_neighborFinset x y).1 (mem_filter.mp hxy).1
      have ez := (G.mem_neighborFinset z y).1 (mem_filter.mp hzy).1
      exact hn ⟨x,y,z,(mem_layer G x 3).1 hx,(mem_filter.mp hxy).2,
        (mem_layer G z 3).1 hz,hne,ex,ez.symm⟩
    have hsub : D.biUnion R⊆Q := by
      intro y hy
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp hy
      exact (mem_layer G y 6).2 (mem_filter.mp ha).2
    have h := card_le_card hsub
    rw [card_biUnion hdis] at h
    have hsum : (∑ a∈D,(R a).card)=∑ _a∈D,(3:Nat) :=
      sum_congr rfl hrow
    rw [hsum] at h
    have hcount : 3*(layer G 3).card≤(layer G 6).card := by
      simpa [D,Q,Nat.mul_comm] using h
    omega
  obtain ⟨x,y,z,hx,hy,hz,hxz,e,l⟩ := hshare
  exact lean1_shared_cubic_clean hc hx hy hz hxz e l h3hi cover


end Main7A2.Lean2Equality.Physical
#print axioms Main7A2.Lean2Equality.Physical.six_cubic_shave
#print axioms Main7A2.Lean2Equality.Physical.six_cubic_second_low_colour
#print axioms Main7A2.Lean2Equality.Physical.six_cubic_palette
#print axioms Main7A2.Lean2Equality.Physical.lean1_six_remote_cubic_arm
#print axioms Main7A2.Lean2Equality.Physical.lean1_shared_no_triangle
#print axioms Main7A2.Lean2Equality.Physical.lean1_shared_cubic_clean
#print axioms Main7A2.Lean2Equality.Physical.lean1_pure_cubic_bad_impossible
