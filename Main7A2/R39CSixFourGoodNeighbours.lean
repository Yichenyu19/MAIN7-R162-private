import Main7A2.R39CSixFourTwoRetained
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace SixFourRoot
variable {x y : V} (R : SixFourRoot G x y)
include R

/-- A retained nonfull leaf must have degree six. -/
theorem retained_leaf_degree_ge_six (hc : SevenCritical G)
    {s : V} (hsx : s ≠ x) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c : Fin 7} (hcR : c ∈ commonPresent φ)
    (l : (FanRoot G x y).Adj y s) (hl : φ.colour l ≠ c) :
    6 ≤ G.degree s := by
  classical
  let K := (univ : Finset (Fin 7)).erase c
  let H := φ.rootedRetention K
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sy,fy⟩ :=
    AuditGeneralPalette.near_tight_kernel hc.no_seven_colour R.edge
      (by rw [R.dx,R.dy]) (by rw [R.dx]; decide) (by rw [R.dy]; decide)
      φ c (mem_filter.mp hcR).2.1 (mem_filter.mp hcR).2.2
  have hls : H.Adj y s := .inl ⟨l,mem_erase.mpr ⟨hl,mem_univ _⟩⟩
  have hsF := fy s hls hsx
  have hsub : F ≤ G := hFH.trans (AuditGeneralPalette.retained_le R.edge φ K)
  have hle := SimpleGraph.degree_le_of_le hsub (v := s)
  omega

/-- A common-colour nonfull leaf excludes every retained remote arm. -/
theorem common_nonfull_leaf_no_low_leg (hc : SevenCritical G)
    {s w z : V} (hs : G.degree s ≤ 6) (hsx : s ≠ x)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hz : G.degree z ≤ 5) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c : Fin 7} (hcR : c ∈ commonPresent φ)
    (l : (FanRoot G x y).Adj y s) (hl : φ.colour l = c)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ≠ c) (hwy : w ≠ y) : False := by
  classical
  have hg := R.retained_leg hc hxw hxz hyz hz φ hcR f g hf
  have hzs : z ≠ s := by
    intro he
    subst s
    exact φ.proper g.symm l.symm hwy
      ((φ.symmetric g.symm).trans (hg.trans (hl.symm.trans (φ.symmetric l.symm).symm)))
  have no_y (ρ : ProperEdgeColouring (FanRoot G x y) 7) (hc' : c ∈ commonPresent ρ)
      (hl' : ρ.colour l = c) (hf' : ρ.colour f ≠ c)
      {p : Fin 7} (hp : ρ.Missing y p) (hps : ρ.Missing s p) : False := by
    have hsep := single_edge_component_separate ρ l hp hps hyz.symm hzs
    rw [hl'] at hsep
    exact hsep (R.retained_leg_link hc hxw hxz hyz hz ρ hc' hp f g hf')
  have hcount := φ.degree_add_fanMissing R.edge s
  simp only [hsx,l.ne.symm,or_self,ite_false,Nat.add_zero] at hcount
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ s).card by omega)
  have hms := (mem_filter.mp hm).2
  have hmc : m ≠ c := fun h => hms l.symm ((φ.symmetric l.symm).trans (hl.trans h.symm))
  rcases R.coverage hc φ hcR hmc with hmx | hmy
  · obtain ⟨p,hpy,_⟩ := r39c_six_y_missing_avoiding R φ ∅ (by simp)
    obtain ⟨ψ,hX,hY,hS,_,_,_,hps⟩ :=
      quartic_exterior_swap hc R.edge hsx l.ne.symm φ hmx hpy (.inl hms)
    have hc' : c ∈ commonPresent ψ := mem_filter.mpr ⟨mem_univ _,
      fun h => (mem_filter.mp hcR).2.1 ((hX c).1 h),
      fun h => (mem_filter.mp hcR).2.2 ((hY c).1 h)⟩
    exact no_y ψ hc' ((hS l).trans hl) ((hS f).trans_ne hf)
      ((hY p).2 hpy) (hps.2 hms)
  · exact no_y φ hcR hl hf hmy hms

end SixFourRoot

/-- The weaker, sufficient six-end good-neighbour bound. This avoids
the full common-stem case of CLMZ 2.11. -/
theorem r39c_six_four_three_good (hc : SevenCritical G)
    {x y : V} (R : SixFourRoot G x y) :
    3 ≤ ((fullNeighbours G y).filter (fun w => lowHits G w ⊆ {x})).card := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.edge
  obtain ⟨c,hcR⟩ := R.common_singleton hc φ
  have hc' : c ∈ commonPresent φ := by rw [hcR]; simp
  let N := (G.neighborFinset y).erase x
  let F := fullNeighbours G y
  let A := F.filter (fun w => lowHits G w ⊆ {x})
  let B := F.filter (fun w => ¬ lowHits G w ⊆ {x})
  let T := B.filter (fun w => ∃ f : (FanRoot G x y).Adj y w, φ.colour f ≠ c)
  let U := B.filter (fun w => ¬ ∃ f : (FanRoot G x y).Adj y w, φ.colour f ≠ c)
  have hN : N.card = 5 := by
    dsimp [N]
    rw [card_erase_of_mem ((G.mem_neighborFinset y x).2 R.edge.symm),
      SimpleGraph.card_neighborFinset_eq_degree,R.dy]
  have hFsub : F ⊆ N := by
    intro w hw
    obtain ⟨e,hw7⟩ := (mem_fullNeighbours G y w).1 hw
    have hwx : w ≠ x := by intro h; have hx := R.dx; rw [← h,hw7] at hx; omega
    exact mem_erase.mpr ⟨hwx,(G.mem_neighborFinset y w).2 e⟩
  have hFmax := card_le_card hFsub
  have hFmin : 4 ≤ F.card := by
    have hval := hc.vizing_adjacency R.edge.symm
    let K := (G.neighborFinset y).filter (fun w => G.degree w = 7 ∧ w ≠ x)
    change 8 ≤ G.degree x + K.card at hval
    have hsub : K ⊆ F := by
      intro w hw
      obtain ⟨hm,h7,_⟩ := mem_filter.mp hw
      exact (mem_fullNeighbours G y w).2 ⟨(G.mem_neighborFinset y w).1 hm,h7⟩
    have h := card_le_card hsub
    have hx := R.dx
    omega
  have stem (w : V) (hw : w ∈ F) : (FanRoot G x y).Adj y w := by
    have e := ((mem_fullNeighbours G y w).1 hw).1
    exact (fanRoot_adj_of_ne e.symm (mem_erase.mp (hFsub hw)).1 e.ne.symm).symm
  have arm (w : V) (hw : w ∈ B) :
      ∃ z : V, x ≠ z ∧ y ≠ z ∧ G.degree z ≤ 5 ∧ (FanRoot G x y).Adj w z := by
    obtain ⟨hwF,hn⟩ := mem_filter.mp hw
    have hh : ∃ z ∈ lowHits G w, z ≠ x := by
      by_contra h
      apply hn
      intro z hz
      rw [mem_singleton]
      by_contra he
      exact h ⟨z,hz,he⟩
    obtain ⟨z,hz,hzx⟩ := hh
    obtain ⟨ewz,hz5⟩ := (mem_lowHits G w z).1 hz
    have hyz : y ≠ z := by intro h; rw [← h,R.dy] at hz5; omega
    have hwx := (mem_erase.mp (hFsub hwF)).1
    exact ⟨z,hzx.symm,hyz,hz5,fanRoot_adj_of_ne ewz hwx (stem w hwF).ne.symm⟩
  have hT : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro w hw u hu
    obtain ⟨hwB,f,hf⟩ := mem_filter.mp hw
    obtain ⟨huB,j,hj⟩ := mem_filter.mp hu
    by_contra hwu
    have hwF := (mem_filter.mp hwB).1
    have huF := (mem_filter.mp huB).1
    have hw7 := ((mem_fullNeighbours G y w).1 hwF).2
    have hu7 := ((mem_fullNeighbours G y u).1 huF).2
    have hwx := (mem_erase.mp (hFsub hwF)).1
    have hux := (mem_erase.mp (hFsub huF)).1
    obtain ⟨z,hxz,hyz,hz,g⟩ := arm w hwB
    obtain ⟨t,hxt,hyt,ht,d⟩ := arm u huB
    have hax := (R.coverage hc φ hc' hf).resolve_right (fun h => h f rfl)
    have hbx := (R.coverage hc φ hc' hj).resolve_right (fun h => h j rfl)
    let P : QuarticPalette φ (φ.colour f) (φ.colour j) c :=
      ⟨hax,hbx,φ.proper f j hwu,hc'⟩
    exact r39c_six_four_two_retained_impossible hc R hw7 hu7 hwx.symm hux.symm hwu
      hxz hxt hyz hyt hz ht φ P f g j d rfl rfl
  have hU : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro w hw u hu
    obtain ⟨hwB,hnw⟩ := mem_filter.mp hw
    obtain ⟨huB,hnu⟩ := mem_filter.mp hu
    have f := stem w (mem_filter.mp hwB).1
    have j := stem u (mem_filter.mp huB).1
    have hf : φ.colour f = c := by by_contra h; exact hnw ⟨f,h⟩
    have hj : φ.colour j = c := by by_contra h; exact hnu ⟨j,h⟩
    by_contra h
    exact φ.proper f j h (hf.trans hj.symm)
  have hpart := card_filter_add_card_filter_not (s := F) (fun w => lowHits G w ⊆ {x})
  change A.card + B.card = F.card at hpart
  have hpart' := card_filter_add_card_filter_not (s := B)
    (fun w => ∃ f : (FanRoot G x y).Adj y w, φ.colour f ≠ c)
  change T.card + U.card = B.card at hpart'
  change 3 ≤ A.card
  by_cases h5 : F.card = 5
  · omega
  have hF4 : F.card = 4 := by omega
  obtain ⟨s,hsN,hsnot⟩ := exists_mem_notMem_of_card_lt_card (show F.card < N.card by omega)
  obtain ⟨hsx,hsN'⟩ := mem_erase.mp hsN
  have eys := (G.mem_neighborFinset y s).1 hsN'
  have hs7 : G.degree s ≠ 7 := fun h => hsnot ((mem_fullNeighbours G y s).2 ⟨eys,h⟩)
  have hmax := hc.max_degree_le s
  have hs6 : G.degree s ≤ 6 := by omega
  have l := (fanRoot_adj_of_ne eys.symm hsx eys.ne.symm).symm
  have hT0 : T.card = 0 := by
    by_contra h
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨hwB,f,hf⟩ := mem_filter.mp hw
    have hwF := (mem_filter.mp hwB).1
    have hwx := (mem_erase.mp (hFsub hwF)).1
    obtain ⟨z,hxz,hyz,hz,g⟩ := arm w hwB
    by_cases hl : φ.colour l = c
    · exact R.common_nonfull_leaf_no_low_leg hc hs6 hsx hwx.symm hxz hyz hz φ hc'
        l hl f g hf f.ne.symm
    · have hsd := R.retained_leaf_degree_ge_six hc hsx φ hc' l hl
      exact R.retained_leaf_no_low_leg hc (by omega : G.degree s = 6) hsx
        hwx.symm hxz hyz hz φ hc' l hl f g hf
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.SixFourRoot.retained_leaf_degree_ge_six
#print axioms Main7A2.AuditSpecial.SixFourRoot.common_nonfull_leaf_no_low_leg
#print axioms Main7A2.AuditSpecial.r39c_six_four_three_good
