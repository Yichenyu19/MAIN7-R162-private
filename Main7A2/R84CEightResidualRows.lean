import Main7A2.R83CEightFullTables
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem eight_full_cover (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card=8)
    (h3 : (degreeClass G 3).card=0) (h4 : (degreeClass G 4).card=0) :
    ∀ v, v∈degreeClass G 2 ∨ v∈TwoSupports G ∨ v∈CleanSix G ∨ v∈degreeClass G 5 := by
  intro v
  have hm := min_degree_two hc v
  have hd := hc.degree_le_six v
  have hn3 : G.degree v≠3 := by
    intro h
    have hp := card_pos.mpr (show (degreeClass G 3).Nonempty from ⟨v,(mem_degreeClass G v 3).2 h⟩)
    omega
  have hn4 : G.degree v≠4 := by
    intro h
    have hp := card_pos.mpr (show (degreeClass G 4).Nonempty from ⟨v,(mem_degreeClass G v 4).2 h⟩)
    omega
  have h : G.degree v=2 ∨ G.degree v=5 ∨ G.degree v=6 := by omega
  rcases h with h | h | h
  · exact Or.inl ((mem_degreeClass G v 2).2 h)
  · exact Or.inr (Or.inr (Or.inr ((mem_degreeClass G v 5).2 h)))
  · have hv := (mem_degreeClass G v 6).2 h
    rw [(two_two_eight_saturation hc h2 hQ).2.2.1] at hv
    rcases mem_union.mp hv with hv | hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr (Or.inl hv))

theorem eight_clean_residual_row (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card=8)
    (h3 : (degreeClass G 3).card=0) (h4 : (degreeClass G 4).card=0)
    {c : V} (hc' : c∈CleanSix G) :
    ((G.neighborFinset c).filter (fun v => v∈CleanSix G ∨ v∈degreeClass G 5)).card=2 := by
  classical
  obtain ⟨hC,hU,he,hcross⟩ := two_two_eight_saturation hc h2 hQ
  let N := G.neighborFinset c
  let R := N.filter (fun v => v∈CleanSix G ∨ v∈degreeClass G 5)
  have hs : TwoSupports G ⊆ N := fun q hq => (G.mem_neighborFinset c q).2 (hcross q hq c hc').symm
  have hdis : Disjoint (TwoSupports G) R := by
    apply disjoint_left.mpr
    intro v hv hr
    rcases (mem_filter.mp hr).2 with h | h
    · exact disjoint_left.mp (two_support_clean_disjoint hc) hv h
    · obtain ⟨a,ha,e⟩ := two_support_mem.mp hv
      have hv6 := two_owner_full hc ha e
      have hv5 := (mem_degreeClass G v 5).1 h
      omega
  have hEq : TwoSupports G ∪ R=N := by
    apply Subset.antisymm
    · exact union_subset hs (filter_subset _ _)
    · intro v hv
      rcases eight_full_cover hc h2 hQ h3 h4 v with h | h | h | h
      · have hh := (mem_filter.mp hc').2 v ((G.mem_neighborFinset c v).1 hv)
        have hv2 := (mem_degreeClass G v 2).1 h
        omega
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_filter.mpr ⟨hv,Or.inl h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hv,Or.inr h⟩)
  have hh := congrArg Finset.card hEq
  rw [card_union_of_disjoint hdis,hU] at hh
  have hn : N.card=6 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact (mem_degreeClass G c 6).1 (mem_filter.mp hc').1
  change R.card=2
  omega

theorem eight_five_four_rows (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card=8)
    (h3 : (degreeClass G 3).card=0) (h4 : (degreeClass G 4).card=0)
    (h5 : (degreeClass G 5).card=4) :
    (∀ v∈degreeClass G 5, neighboursIn G (CleanSix G) v=2) ∧
    (∀ c∈CleanSix G, neighboursIn G (degreeClass G 5) c=2) := by
  classical
  let W := degreeClass G 5
  let C := CleanSix G
  have hw : W.card=4 := h5
  have hc4 : C.card=4 := (two_two_eight_saturation hc h2 hQ).1
  have hl (v : V) (hv : v∈W) : 2≤neighboursIn G C v :=
    (two_two_eight_five_row hc h2 hQ h3 h4 hv).1
  have hcap := two_two_eight_clean_capacity hc h2 hQ
  change edgesBetween G W C≤8 at hcap
  have hrow (v : V) (hv : v∈W) : neighboursIn G C v=2 := by
    have hs := sum_le_sum (s:=W.erase v) (fun w hw => hl w (mem_erase.mp hw).2)
    simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hv,hw] at hs
    norm_num at hs
    have hsum := sum_erase_add (f:=neighboursIn G C) W hv
    change (∑ w ∈ W.erase v, neighboursIn G C w)+neighboursIn G C v=edgesBetween G W C at hsum
    have hh := hl v hv
    omega
  have htotal : edgesBetween G W C=8 := by
    unfold edgesBetween
    rw [sum_congr rfl hrow]
    simp [hw]
  refine ⟨hrow,?_⟩
  have hu (c : V) (hc' : c∈C) : neighboursIn G W c≤2 := by
    have hh := eight_clean_residual_row hc h2 hQ h3 h4 hc'
    have hs : W.filter (G.Adj c) ⊆ (G.neighborFinset c).filter (fun v => v∈C ∨ v∈W) := by
      intro v hv
      exact mem_filter.mpr ⟨(G.mem_neighborFinset c v).2 (mem_filter.mp hv).2,Or.inr (mem_filter.mp hv).1⟩
    have hl := card_le_card hs
    change ((G.neighborFinset c).filter (fun v => v∈C ∨ v∈W)).card=2 at hh
    rw [r35c_neighboursIn_card]
    omega
  intro c hc'
  have hs := sum_le_sum (s:=C.erase c) (fun v hv => hu v (mem_erase.mp hv).2)
  simp only [sum_const,nsmul_eq_mul] at hs
  have hce : (C.erase c).card=3 := by rw [card_erase_of_mem hc',hc4]
  rw [hce] at hs
  norm_num at hs
  have hsum := sum_erase_add (f:=neighboursIn G W) C hc'
  change (∑ v ∈ C.erase c, neighboursIn G W v)+neighboursIn G W c=edgesBetween G C W at hsum
  rw [edgesBetween_comm G C W,htotal] at hsum
  have hh := hu c hc'
  change neighboursIn G W c=2
  omega

theorem eight_five_two_complete (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card=8)
    (h3 : (degreeClass G 3).card=0) (h4 : (degreeClass G 4).card=0)
    (h5 : (degreeClass G 5).card=2) :
    ∀ v∈degreeClass G 5, ∀ c∈CleanSix G, G.Adj v c := by
  intro v hv c hc'
  have h := (two_two_eight_five_row hc h2 hQ h3 h4 hv).2
  have hC := (two_two_eight_saturation hc h2 hQ).1
  rw [r35c_neighboursIn_card,h5] at h
  have he : (CleanSix G).filter (G.Adj v)=CleanSix G :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  exact (mem_filter.mp (he.symm ▸ hc')).2

end Main7A2.SixDensityLocal
#print axioms Main7A2.SixDensityLocal.eight_full_cover
#print axioms Main7A2.SixDensityLocal.eight_clean_residual_row
#print axioms Main7A2.SixDensityLocal.eight_five_four_rows
#print axioms Main7A2.SixDensityLocal.eight_five_two_complete
