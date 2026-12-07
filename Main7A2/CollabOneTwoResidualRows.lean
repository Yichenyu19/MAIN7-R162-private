import Main7A2.CollabOneTwoCertificateTransfer
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The only variable edges occur in the residual layer. -/
def OneTwoResidual (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (activeSix G ∪ CleanSix G) ∪ degreeClass G 5

theorem one_two_cover (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2) (v : V) :
    G.degree v=2 ∨ G.degree v=3 ∨ v∈TwoSupports G ∨ v∈OneTwoResidual G := by
  have hm := min_degree_two hc v
  have hcap := hc.degree_le_six v
  have h4 := (one_two_unique_bad_profile hc h2 hQ hbad).2.1
  have hv4 : G.degree v≠4 := by
    intro h
    have hh := card_pos.mpr (show (degreeClass G 4).Nonempty from
      ⟨v,(mem_degreeClass G v 4).2 h⟩)
    omega
  have hh : G.degree v=2 ∨ G.degree v=3 ∨ G.degree v=5 ∨ G.degree v=6 := by omega
  rcases hh with h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (mem_union_right _ ((mem_degreeClass G v 5).2 h))))
  · have hv : v∈degreeVertices G 6 := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [six_population_union hc] at hv
    rcases mem_union.mp hv with hv|hv
    · rcases mem_union.mp hv with hv|hv
      · exact Or.inr (Or.inr (Or.inl hv))
      · exact Or.inr (Or.inr (Or.inr (mem_union_left _ (mem_union_right _ hv))))
    · exact Or.inr (Or.inr (Or.inr (mem_union_left _ (mem_union_left _ hv))))

theorem residual_degree_ge_five {v : V} (hv : v∈OneTwoResidual G) :
    5≤G.degree v := by
  rcases mem_union.mp hv with h|h
  · rcases mem_union.mp h with h|h
    · have := (mem_filter.mp (mem_sdiff.mp h).1).2
      omega
    · have := (mem_degreeClass G v 6).1 (mem_filter.mp h).1
      omega
  · have := (mem_degreeClass G v 5).1 h
    omega

theorem residual_support_disjoint (hc : SixCritical G) :
    Disjoint (TwoSupports G) (OneTwoResidual G) := by
  apply disjoint_left.mpr
  intro v hv hw
  rcases mem_union.mp hw with h|h
  · rcases mem_union.mp h with h|h
    · exact (mem_sdiff.mp h).2 (mem_union_left _ hv)
    · exact disjoint_left.mp (two_support_clean_disjoint hc) hv h
  · obtain ⟨z,hz,e⟩ := two_support_mem.mp hv
    have h6 := two_owner_full hc hz e
    have h5 := (mem_degreeClass G v 5).1 h
    omega

theorem one_two_support_row (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    {z p : V} (hz : G.degree z=2) (e : G.Adj z p) :
    G.neighborFinset p ⊆ insert z ((TwoSupports G).erase p ∪ CleanSix G) := by
  intro v hv
  have ev := (G.mem_neighborFinset p v).1 hv
  have hp := two_support_mem.mpr ⟨z,hz,e⟩
  rcases one_two_cover hc h2 hQ hbad v with h|h|h|h
  · exact mem_insert.mpr (Or.inl (two_owner_private hc hz e.symm ev (by omega)))
  · have he := two_owner_private hc hz e.symm ev (by omega)
    rw [he,hz] at h
    omega
  · exact mem_insert.mpr (Or.inr (mem_union_left _ (mem_erase.mpr ⟨ev.ne.symm,h⟩)))
  · rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact (active_two_nonadj hc h hp ev).elim
      · exact mem_insert.mpr (Or.inr (mem_union_right _ h))
    · exact (five_avoids_two_support hc ((mem_degreeClass G v 5).1 h) hp ev.symm).elim

theorem one_two_clean_row (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    {c : V} (hcC : c∈CleanSix G) :
    G.neighborFinset c=TwoSupports G ∪ ((OneTwoResidual G).filter (G.Adj c)) := by
  classical
  let P := TwoSupports G
  let B := OneTwoResidual G
  have hP := (one_two_populations hc h2 hQ hbad).1
  have hp := one_two_clean_support_count hc h2 hQ hbad hcC
  rw [r35c_neighboursIn_card] at hp
  have he : P.filter (G.Adj c)=P := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    change ((P.filter (G.Adj c)).card:ℤ)=2 at hp
    change P.card=2 at hP
    omega
  apply Subset.antisymm
  · intro v hv
    have e := (G.mem_neighborFinset c v).1 hv
    rcases one_two_cover hc h2 hQ hbad v with h|h|h|h
    · have h' := (mem_filter.mp hcC).2 v e
      omega
    · have h' := (mem_filter.mp hcC).2 v e
      omega
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mpr ⟨h,e⟩)
  · intro v hv
    apply (G.mem_neighborFinset c v).2
    rcases mem_union.mp hv with h|h
    · change v∈P at h
      exact (mem_filter.mp (he.symm ▸ h)).2
    · exact (mem_filter.mp h).2

theorem one_two_clean_residual_degree (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    {c : V} (hcC : c∈CleanSix G) :
    neighboursIn G (OneTwoResidual G) c=4 := by
  have hP := (one_two_populations hc h2 hQ hbad).1
  have h := congrArg Finset.card (one_two_clean_row hc h2 hQ hbad hcC)
  have hd : Disjoint (TwoSupports G) ((OneTwoResidual G).filter (G.Adj c)) :=
    disjoint_left.mpr (fun _ hp hr => disjoint_left.mp (residual_support_disjoint hc) hp (mem_filter.mp hr).1)
  rw [G.card_neighborFinset_eq_degree,card_union_of_disjoint hd,hP] at h
  have hc6 := (mem_degreeClass G c 6).1 (mem_filter.mp hcC).1
  rw [r35c_neighboursIn_card]
  omega

theorem one_two_active_residual_degree (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    {q : V} (hq : q∈activeSix G) :
    neighboursIn G (OneTwoResidual G) q=4 := by
  classical
  have h := one_two_active_full_count hc h2 hQ hbad hq
  have hd : Disjoint (TwoSupports G ∪ CleanSix G) (activeSix G) :=
    disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 h)
  have hCR : Disjoint (CleanSix G) (activeSix G) :=
    disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 (mem_union_right _ h))
  have hRW : Disjoint (activeSix G ∪ CleanSix G) (degreeClass G 5) := by
    apply disjoint_left.mpr
    intro v hv hw
    have h5 := (mem_degreeClass G v 5).1 hw
    rcases mem_union.mp hv with hv|hv
    · have := (mem_filter.mp (mem_sdiff.mp hv).1).2
      omega
    · have := (mem_degreeClass G v 6).1 (mem_filter.mp hv).1
      omega
  have hz : neighboursIn G (degreeClass G 5) q=0 := by
    rw [r35c_neighboursIn_card]
    have he : (degreeClass G 5).filter (G.Adj q)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact one_two_five_avoids_active hc h2 hQ hbad
        ((mem_degreeClass G v 5).1 (mem_filter.mp hv).1) hq (mem_filter.mp hv).2.symm
    rw [he,card_empty]
    norm_num
  rw [six_population_union hc,neighboursIn_disjoint_union G hd,
    neighboursIn_disjoint_union G (two_support_clean_disjoint hc),active_two_zero hc hq,zero_add] at h
  unfold OneTwoResidual
  rw [neighboursIn_disjoint_union G hRW,neighboursIn_disjoint_union G hCR.symm,hz]
  omega

theorem one_two_five_residual_degree (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    {v : V} (hv : v∈degreeClass G 5) :
    neighboursIn G (OneTwoResidual G) v=5 := by
  have hv5 := (mem_degreeClass G v 5).1 hv
  have he : (OneTwoResidual G).filter (G.Adj v)=G.neighborFinset v := by
    ext w
    constructor
    · exact fun h => (G.mem_neighborFinset v w).2 (mem_filter.mp h).2
    · intro hw
      have e := (G.mem_neighborFinset v w).1 hw
      refine mem_filter.mpr ⟨?_,e⟩
      rcases one_two_cover hc h2 hQ hbad w with h|h|h|h
      · have hh := (edge_minimal hc).adj_degree_sum_ge e
        omega
      · have hh := (G.mem_neighborFinset w v).2 e.symm
        rw [one_two_cubic_exact hc h2 hQ hbad h] at hh
        have := (mem_filter.mp (mem_sdiff.mp hh).1).2
        omega
      · exact (five_avoids_two_support hc hv5 h e).elim
      · exact h
  rw [r35c_neighboursIn_card,he,G.card_neighborFinset_eq_degree,hv5]
  norm_num

end Main7A2.Collab
#print axioms Main7A2.Collab.one_two_cover
#print axioms Main7A2.Collab.one_two_support_row
#print axioms Main7A2.Collab.one_two_clean_residual_degree
#print axioms Main7A2.Collab.one_two_active_residual_degree
#print axioms Main7A2.Collab.one_two_five_residual_degree
