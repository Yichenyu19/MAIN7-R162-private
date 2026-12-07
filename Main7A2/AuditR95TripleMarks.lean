import Main7A2.AuditR95TripleBudget
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r95_zero_slack (hc : SevenCritical G) (hb : Budget G = 0)
    {s : V} (hs : s ∈ MarkedSix G) : Slack G s = 0 := by
  have h := global_slack hc
  have h1 : 0 ≤ edgesBetween G (MarkedSix G) (Low G) := by
    unfold edgesBetween
    exact sum_nonneg (fun v _ => by rw [r35c_neighboursIn_card]; positivity)
  have h2 : 0 ≤ edgesBetween G (MarkedSix G) (DoubleFull G) := by
    unfold edgesBetween
    exact sum_nonneg (fun v _ => by rw [r35c_neighboursIn_card]; positivity)
  have h3 := single_le_sum (f := Slack G) (fun v hv => slack_nonneg hc hv) hs
  have h4 := slack_nonneg hc hs
  omega

theorem r95_triple_no_shared_mark (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p w s x y : V} (hp : G.degree p = 4) (hw : w ∈ fullNeighbours G p)
    (ht : 3 ≤ (lowHits G w).card)
    (hs : G.degree s = 6) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hxy : x ≠ y) (ex : G.Adj s x) (ey : G.Adj s y) : False := by
  classical
  have hm : s ∈ MarkedSix G := mem_filter.mpr ⟨(mem_degreeClass G s 6).2 hs,x,hx,ex⟩
  have hsl := r95_zero_slack hc (r95_triple_budget_zero hc hS hp hw ht).1 hm
  obtain ⟨hax,hay⟩ := shared_owner_common_bounds hc hS hs hx hy hxy ex ey
  have ha := (r94_triple_five_count hc hS hp hw ht).1
  have hz := (r94_triple_five_count hc hS hp hw ht).2.2
  have hA : FiveVertices G = {x,y} := by
    apply (eq_of_subset_of_card_le (show ({x,y}:Finset V) ⊆ FiveVertices G from by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_filter.mpr ⟨mem_univ _,hx⟩
      · rw [mem_singleton] at hv
        subst v
        exact mem_filter.mpr ⟨mem_univ _,hy⟩) (by rw [ha,card_pair hxy])).symm
  have hclean : ActualClean G = ∅ := card_eq_zero.mp hz
  have hP : (PureFull G).filter (G.Adj s) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvP,ev⟩ := mem_filter.mp hv
    have hvO : v ∈ PureOwned G := by
      rw [pure_owned_partition,hclean,empty_union] at hvP
      exact hvP
    have hpos := (mem_filter.mp hvO).2
    rw [r35c_neighboursIn_card] at hpos
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((FiveVertices G).filter (G.Adj v)).card by omega)
    obtain ⟨huA,eu⟩ := mem_filter.mp hu
    rw [hA] at huA
    rcases mem_insert.mp huA with hu | hu
    · subst u
      have hmem : v ∈ ((PureFull G).filter (G.Adj s)).filter (G.Adj x) :=
        mem_filter.mpr ⟨hv,eu.symm⟩
      have h := card_pos.mpr ⟨v,hmem⟩
      omega
    · rw [mem_singleton] at hu
      subst u
      have hmem : v ∈ ((PureFull G).filter (G.Adj s)).filter (G.Adj y) :=
        mem_filter.mpr ⟨hv,eu.symm⟩
      have h := card_pos.mpr ⟨v,hmem⟩
      omega
  have hrow := marked_row hc hm
  have hJ : 0 < neighboursIn G (FiveVertices G) s := by
    rw [r35c_neighboursIn_card]
    have h := card_pos.mpr (show ((FiveVertices G).filter (G.Adj s)).Nonempty from
      ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,ex⟩⟩)
    omega
  have hL : 0 ≤ neighboursIn G (Low G) s := by rw [r35c_neighboursIn_card]; positivity
  have hD : 0 ≤ neighboursIn G (DoubleFull G) s := by rw [r35c_neighboursIn_card]; positivity
  have hP0 : neighboursIn G (PureFull G) s = 0 := by rw [r35c_neighboursIn_card,hP,card_empty]; norm_num
  omega

theorem r95_triple_mark_incidence (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p w : V} (hp : G.degree p = 4) (hw : w ∈ fullNeighbours G p)
    (ht : 3 ≤ (lowHits G w).card) :
    edgesBetween G (FiveVertices G) (degreeClass G 6) = 4 ∧ (MarkedSix G).card = 4 := by
  classical
  have ha := (r94_triple_five_count hc hS hp hw ht).1
  have hrow (x : V) (hx : x ∈ FiveVertices G) : neighboursIn G (degreeClass G 6) x = 2 := by
    have hx5 := (mem_filter.mp hx).2
    have hf := (r94_triple_owner_equality hc hS hp hw ht hx5).1
    have h := r68_five_six_full_partition hc hx5
      (fun v e hv => r44c_no_tight45 G hc hS hv hx5 e.symm)
      (fun v e hv => r94_triple_fives_independent hc hS hp hw ht hx5 hv e)
    have he : (degreeClass G 6).filter (G.Adj x) =
        (G.neighborFinset x).filter (fun v => G.degree v = 6) := by
      ext v
      simp [mem_degreeClass,G.mem_neighborFinset,and_comm]
    rw [r35c_neighboursIn_card,he]
    omega
  have hj : edgesBetween G (FiveVertices G) (degreeClass G 6) = 4 := by
    unfold edgesBetween
    rw [sum_congr rfl hrow]
    simp [ha]
  have hmark (s : V) (hs : s ∈ MarkedSix G) : neighboursIn G (FiveVertices G) s = 1 := by
    obtain ⟨hs6,x,hx,ex⟩ := mem_filter.mp hs
    have h6 := (mem_degreeClass G s 6).1 hs6
    have hE : (FiveVertices G).filter (G.Adj s) = {x} := by
      ext y
      simp only [mem_filter,mem_singleton]
      constructor
      · rintro ⟨hy,ey⟩
        by_contra hn
        exact r95_triple_no_shared_mark hc hS hp hw ht h6 hx (mem_filter.mp hy).2
          (fun h => hn h.symm) ex ey
      · intro h
        subst y
        exact ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,ex⟩
    rw [r35c_neighboursIn_card,hE,card_singleton]
    norm_num
  have hc' : edgesBetween G (MarkedSix G) (FiveVertices G) = ((MarkedSix G).card:ℤ) := by
    unfold edgesBetween
    rw [sum_congr rfl hmark]
    simp
  rw [marks_cover_five_edges,edgesBetween_comm G (degreeClass G 6) (FiveVertices G),hj] at hc'
  exact ⟨hj,by omega⟩

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r95_zero_slack
#print axioms Main7A2.AuditSpecial.MarkedBudget.r95_triple_no_shared_mark
#print axioms Main7A2.AuditSpecial.MarkedBudget.r95_triple_mark_incidence
