import Main7A2.AuditR98HalfSigmaBudget
import Main7A2.AuditR76R66ReceiverBudget
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r98_single_mark_set {x : V} (hx : FiveVertices G = {x}) :
    MarkedSix G = (G.neighborFinset x).filter (fun v => G.degree v = 6) := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨hv6,y,hy,e⟩ := mem_filter.mp hv
    have hyA : y ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,hy⟩
    rw [hx,mem_singleton] at hyA
    exact mem_filter.mpr ⟨(G.mem_neighborFinset x v).2 (hyA ▸ e.symm),(mem_degreeClass G v 6).1 hv6⟩
  · intro hv
    obtain ⟨hvN,hv6⟩ := mem_filter.mp hv
    have hxA : x ∈ FiveVertices G := by rw [hx]; simp
    exact mem_filter.mpr ⟨(mem_degreeClass G v 6).2 hv6,x,(mem_filter.mp hxA).2,
      ((G.mem_neighborFinset x v).1 hvN).symm⟩

theorem r98_half_sigma_mark_rows (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hσ : (∑ v ∈ FiveVertices G, clmzCharge G v) = 1/2) :
    (MarkedSix G).card = 2 ∧
    ∀ s ∈ MarkedSix G, neighboursIn G (ActualClean G) s = 1 ∧
      neighboursIn G (DoubleFull G) s = 0 ∧ Slack G s = 0 := by
  classical
  obtain ⟨x,hx,_,_,_,hs⟩ := r98_half_sigma_single hc hS hσ
  obtain ⟨y,hy,_,_,_,hU,hZ,_,_⟩ := r98_half_sigma_population hc hS hσ
  have hM : (MarkedSix G).card = 2 := by rwa [r98_single_mark_set hx]
  refine ⟨hM,?_⟩
  intro s hm
  have hs6 := (mem_degreeClass G s 6).1 (mem_filter.mp hm).1
  have es : G.Adj s x := by
    rw [r98_single_mark_set hx] at hm
    exact ((G.mem_neighborFinset x s).1 (mem_filter.mp hm).1).symm
  have hA : neighboursIn G (FiveVertices G) s = 1 := by
    rw [r35c_neighboursIn_card,hx,filter_singleton,if_pos es,card_singleton]
    norm_num
  have hP : PureFull G = ActualClean G := by rw [pure_owned_partition,hU,union_empty]
  have hrow := marked_row hc hm
  rw [hA,hP] at hrow
  have hZle : neighboursIn G (ActualClean G) s ≤ 1 := by
    rw [r35c_neighboursIn_card]
    exact_mod_cast (show ((ActualClean G).filter (G.Adj s)).card ≤ 1 by
      have h := card_filter_le (ActualClean G) (G.Adj s)
      omega)
  have hL : 0 ≤ neighboursIn G (Low G) s := by rw [r35c_neighboursIn_card]; positivity
  have hD : 0 ≤ neighboursIn G (DoubleFull G) s := by rw [r35c_neighboursIn_card]; positivity
  have hZ1 : neighboursIn G (ActualClean G) s = 1 := by omega
  have hD0 : neighboursIn G (DoubleFull G) s = 0 := by omega
  refine ⟨hZ1,hD0,?_⟩
  unfold Slack
  rw [hP,hA,hZ1,hD0]
  omega

/-- Every cubic support and both marks must be adjacent to the
unique clean vertex; hence at most one cubic owner remains. -/
theorem r98_half_sigma_cubic_le_one (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hσ : (∑ v ∈ FiveVertices G, clmzCharge G v) = 1/2) :
    (degreeClass G 3).card ≤ 1 := by
  classical
  obtain ⟨_,_,_,_,hP,_,hZ,_,_⟩ := r98_half_sigma_population hc hS hσ
  obtain ⟨hM,hrows⟩ := r98_half_sigma_mark_rows hc hS hσ
  obtain ⟨z,hz⟩ := card_eq_one.mp hZ
  let C := privateCubicSupports G
  let M := MarkedSix G
  have hC : C.card = 3*(degreeClass G 3).card := by
    have h := r35c_private_cubic_slots G hc hS (no_B_at_low_excess hc hS)
    rw [r67_C_empty_low_excess hc hS,card_empty,Nat.add_zero] at h
    exact h
  have hd : Disjoint C M := by
    apply disjoint_left.mpr
    intro w hw hm
    have h7 := (r76_private_cubic_owner hw).1
    have h6 := (mem_degreeClass G w 6).1 (mem_filter.mp hm).1
    omega
  have hsub : C ∪ M ⊆ G.neighborFinset z := by
    intro w hw
    have h : 1 ≤ neighboursIn G (ActualClean G) w := by
      rcases mem_union.mp hw with hc' | hm
      · have hh := r35c_private_cubic_receiver G hc hc'
        rw [hP,union_empty] at hh
        exact hh
      · exact le_of_eq (hrows w hm).1.symm
    rw [r35c_neighboursIn_card,hz] at h
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (({z}:Finset V).filter (G.Adj w)).card by omega)
    have he := mem_singleton.mp (mem_filter.mp hv).1
    exact (G.mem_neighborFinset z w).2 (he ▸ (mem_filter.mp hv).2.symm)
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hd,SimpleGraph.card_neighborFinset_eq_degree,hC] at hcard
  change M.card = 2 at hM
  have hmax := hc.max_degree_le z
  omega

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r98_single_mark_set
#print axioms Main7A2.AuditSpecial.MarkedBudget.r98_half_sigma_mark_rows
#print axioms Main7A2.AuditSpecial.MarkedBudget.r98_half_sigma_cubic_le_one
