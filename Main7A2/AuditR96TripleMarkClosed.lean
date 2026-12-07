import Main7A2.AuditR96TripleMarkCounting
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A private pure leg supplies its own outside five-owner. -/
theorem r96_private_leg_owner (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s v : V} (hs : G.degree s = 6) (ht : 3 ≤ neighboursIn G (FiveVertices G) s)
    (hv : v ∈ (PureFull G).filter (G.Adj s))
    (h1 : neighboursIn G (FiveVertices G) v = 1) :
    ∃ x ∈ FiveVertices G \ (FiveVertices G).filter (G.Adj s),
      G.Adj x v ∧ (1/2:ℚ) ≤ clmzCharge G x := by
  classical
  have hv7 := (mem_degreeClass G v 7).1 (mem_filter.mp (mem_filter.mp hv).1).1
  have hL := (mem_filter.mp (mem_filter.mp hv).1).2
  have hcard := lowHits_split (G := G) v
  have hcard1 : (lowHits G v).card = 1 := by omega
  have hcnt : ((FiveVertices G).filter (G.Adj v)).card = 1 := by
    rw [r35c_neighboursIn_card] at h1
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((FiveVertices G).filter (G.Adj v)).card by omega)
  obtain ⟨hxA,ex⟩ := mem_filter.mp hx
  have hx5 := (mem_filter.mp hxA).2
  have hcommon : v ∈ ((PureFull G).filter (G.Adj s)).filter (G.Adj x) :=
    mem_filter.mpr ⟨hv,ex.symm⟩
  have hn : ¬ G.Adj s x := by
    intro e
    have hh := (r96_triple_mark_owner_cap hc hS hs ht hx5).2 e
    have hpos := card_pos.mpr ⟨v,hcommon⟩
    omega
  exact ⟨x,mem_sdiff.mpr ⟨hxA,fun h => hn (mem_filter.mp h).2⟩,ex.symm,
    r96_private_five_half hc hS hx5 ((mem_fullNeighbours G x v).2 ⟨ex.symm,hv7⟩) hcard1⟩

/-- Ordinary-three-marked, by an actual finite incidence argument:
three external owners, at least two with private supports, require
at least 5/4 charge, but only one unit remains. -/
theorem r96_ordinary_three_marked_closed (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s : V} (hs : G.degree s = 6) : neighboursIn G (FiveVertices G) s ≤ 2 := by
  classical
  by_contra hn
  have ht : 3 ≤ neighboursIn G (FiveVertices G) s := by omega
  let X := (FiveVertices G).filter (G.Adj s)
  let O := FiveVertices G \ X
  let P := (PureFull G).filter (G.Adj s)
  let C := P.filter (fun v => neighboursIn G (FiveVertices G) v = 1)
  obtain ⟨hO,hC⟩ := r96_triple_mark_private_legs hc hS hs ht
  change 3 ≤ O.card at hO
  change 2 ≤ C.card at hC
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨v,hv,hvn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u}:Finset V).card < C.card by simp; omega)
  have huv : u ≠ v := by intro h; exact hvn (by simp [h])
  obtain ⟨x,hx,ex,hxq⟩ := r96_private_leg_owner hc hS hs ht (mem_filter.mp hu).1 (mem_filter.mp hu).2
  obtain ⟨y,hy,ey,hyq⟩ := r96_private_leg_owner hc hS hs ht (mem_filter.mp hv).1 (mem_filter.mp hv).2
  change x ∈ O at hx
  change y ∈ O at hy
  have hxy : x ≠ y := by
    intro h
    subst y
    have hx5 := (mem_filter.mp (mem_sdiff.mp hx).1).2
    have hcap := (r96_triple_mark_owner_cap hc hS hs ht hx5).1
    have hsub : ({u,v}:Finset V) ⊆ P.filter (G.Adj x) := by
      intro w hw
      rcases mem_insert.mp hw with hw | hw
      · subst w
        exact mem_filter.mpr ⟨(mem_filter.mp hu).1,ex⟩
      · rw [mem_singleton] at hw
        subst w
        exact mem_filter.mpr ⟨(mem_filter.mp hv).1,ey⟩
    have hc' := card_le_card hsub
    rw [card_pair huv] at hc'
    change (P.filter (G.Adj x)).card ≤ 1 at hcap
    omega
  obtain ⟨z,hz,hzn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y}:Finset V).card < O.card by rw [card_pair hxy]; omega)
  have hzq := r94_five_quarter hc hS (mem_filter.mp (mem_sdiff.mp hz).1).2
  have hsub : ({z,x,y}:Finset V) ⊆ O := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with hw | hw | hw <;> subst w <;> assumption
  have hsum := sum_le_sum_of_subset_of_nonneg (f := clmzCharge G) hsub
    (fun w _ _ => r68_ordinary_nonneg hc hS w)
  rw [sum_insert hzn,sum_pair hxy] at hsum
  have hb := (r96_triple_mark_budget hc hS hs ht).2.1
  change (∑ x ∈ O, clmzCharge G x) + ((ActualClean G).card:ℚ) ≤ 1 at hb
  have hclean := r96_triple_mark_no_clean hc hS hs ht
  rw [hclean,card_empty] at hb
  norm_num at hb
  linarith

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r96_private_leg_owner
#print axioms Main7A2.AuditSpecial.MarkedBudget.r96_ordinary_three_marked_closed
