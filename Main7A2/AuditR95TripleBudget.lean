import Main7A2.AuditR94TripleOwnerEquality
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r95_budget_nonneg (hc : SevenCritical G) : 0 ≤ Budget G := by
  have h := global_slack hc
  have h1 : 0 ≤ edgesBetween G (MarkedSix G) (Low G) := by
    unfold edgesBetween
    exact sum_nonneg (fun v _ => by rw [r35c_neighboursIn_card]; positivity)
  have h2 : 0 ≤ edgesBetween G (MarkedSix G) (DoubleFull G) := by
    unfold edgesBetween
    exact sum_nonneg (fun v _ => by rw [r35c_neighboursIn_card]; positivity)
  have h3 : 0 ≤ ∑ s ∈ MarkedSix G, Slack G s :=
    sum_nonneg (fun s hs => slack_nonneg hc hs)
  omega

theorem r95_triple_mixed_cost (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p w : V} (hp : G.degree p = 4) (hw : w ∈ fullNeighbours G p)
    (ht : 3 ≤ (lowHits G w).card) :
    w ∈ MixedOwned G ∧ MixedCost G w = (2/3:ℚ) := by
  classical
  obtain ⟨ha,he,_⟩ := r94_triple_five_count hc hS hp hw ht
  have h7 := ((mem_fullNeighbours G p w).1 hw).2
  have hA : (FiveVertices G).filter (G.Adj w) = FiveVertices G := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    have hsub : FiveVertices G ⊆ (FiveVertices G).filter (G.Adj w) := by
      intro v hv
      have hL : v ∈ lowHits G w := by rw [he]; exact mem_insert_of_mem hv
      exact mem_filter.mpr ⟨hv,((mem_lowHits G w v).1 hL).1⟩
    exact card_le_card hsub
  have hJ : neighboursIn G (FiveVertices G) w = 2 := by rw [r35c_neighboursIn_card,hA,ha]; norm_num
  have h3 : (lowHits G w).card = 3 := by
    have h := (four_full_low_card hc hp hw).2
    omega
  have hL := lowHits_split (G := G) w
  refine ⟨mem_filter.mpr ⟨(mem_degreeClass G w 7).2 h7,by omega,by omega⟩,?_⟩
  unfold MixedCost FiveCredit
  rw [hJ,h3]
  norm_num

theorem r95_other_mixed_cost (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p w v : V} (hp : G.degree p = 4) (hw : w ∈ fullNeighbours G p)
    (ht : 3 ≤ (lowHits G w).card) (hv : v ∈ MixedOwned G) (hn : v ≠ w) :
    MixedCost G v = 1 := by
  classical
  obtain ⟨hv7,hJ,hL⟩ := mem_filter.mp hv
  have hcap : (lowHits G v).card < 3 := by
    by_contra h
    exact hn (r94_triple_unique_globally hc hS hp hw ht
      ((mem_degreeClass G v 7).1 hv7) (by omega))
  have hs := lowHits_split (G := G) v
  have h2 : (lowHits G v).card = 2 := by omega
  have hj : neighboursIn G (FiveVertices G) v = 1 := by omega
  unfold MixedCost FiveCredit
  rw [hj,h2]
  norm_num

theorem r95_triple_budget_zero (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p w : V} (hp : G.degree p = 4) (hw : w ∈ fullNeighbours G p)
    (ht : 3 ≤ (lowHits G w).card) :
    Budget G = 0 ∧ MixedOwned G = {w} := by
  classical
  obtain ⟨ha,_,hz⟩ := r94_triple_five_count hc hS hp hw ht
  obtain ⟨hm,hcost⟩ := r95_triple_mixed_cost hc hS hp hw ht
  have hσ : (∑ x ∈ FiveVertices G, clmzCharge G x) = 2/3 := by
    have hpoint (x : V) (hx : x ∈ FiveVertices G) : clmzCharge G x = (1/3:ℚ) :=
      (r94_triple_owner_equality hc hS hp hw ht (mem_filter.mp hx).2).2.1
    rw [sum_congr rfl hpoint]
    norm_num [ha,nsmul_eq_mul]
  have he : edgesBetween G (FiveVertices G) (FiveVertices G) = 0 := by
    unfold edgesBetween
    apply sum_eq_zero
    intro x hx
    rw [r35c_neighboursIn_card]
    have hz : (FiveVertices G).filter (G.Adj x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact r94_triple_fives_independent hc hS hp hw ht (mem_filter.mp hx).2
        (mem_filter.mp (mem_filter.mp hy).1).2 (mem_filter.mp hy).2
    simp [hz]
  have hsum : (∑ v ∈ (MixedOwned G).erase w, MixedCost G v) = ((MixedOwned G).erase w).card := by
    rw [sum_congr rfl (fun v hv => r95_other_mixed_cost hc hS hp hw ht (mem_erase.mp hv).2 (mem_erase.mp hv).1)]
    simp
  have hs := sum_erase_add (f := MixedCost G) (a := w) (MixedOwned G) hm
  rw [hsum,hcost] at hs
  have hb := budget_charge_identity hc hS (fun x y hx hy e => r44c_no_tight45 G hc hS hy hx e.symm)
  rw [hσ,he,hz,ha,← hs] at hb
  norm_num at hb
  have hn : (0:ℚ) ≤ (Budget G:ℚ) := by exact_mod_cast r95_budget_nonneg hc
  have hcard : (0:ℚ) ≤ ((MixedOwned G).erase w).card := by positivity
  have hb0 : (Budget G:ℚ) = 0 := by linarith
  have hc0 : (((MixedOwned G).erase w).card:ℚ) = 0 := by linarith
  have hz0 : ((MixedOwned G).erase w).card = 0 := by exact_mod_cast hc0
  refine ⟨by exact_mod_cast hb0,?_⟩
  have h := insert_erase hm
  rw [card_eq_zero.mp hz0] at h
  simpa using h.symm

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r95_budget_nonneg
#print axioms Main7A2.AuditSpecial.MarkedBudget.r95_triple_mixed_cost
#print axioms Main7A2.AuditSpecial.MarkedBudget.r95_other_mixed_cost
#print axioms Main7A2.AuditSpecial.MarkedBudget.r95_triple_budget_zero
