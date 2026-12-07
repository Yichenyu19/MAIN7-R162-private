import Main7A2.AuditR96TripleMarkClosed
import Main7A2.R40CQuarticOwnerCounting
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- After Q3 exclusion, every quartic is charged precisely one half
per private support. The mixed ordinary domain is allowed. -/
theorem r97_quartic_exact_charge (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {v : V} (hv : G.degree v = 4) :
    clmzCharge G v = ((PrivateFourSlots G v).card:ℚ)/2 := by
  classical
  let F := fullNeighbours G v
  let P := PrivateFourSlots G v
  let H := HalfFourSlots G v
  have hdis : Disjoint P H := by
    apply disjoint_left.mpr
    intro w hw hh
    have h1 := (mem_filter.mp hw).2
    have h2 := (mem_filter.mp hh).2
    omega
  have hU : P ∪ H = F := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro w hw
    have hlo := (four_full_low_card hc hv hw).1
    have hhi := r95_quartic_Q3_closed hc hS hv hw
    have h : (lowHits G w).card = 1 ∨ (lowHits G w).card = 2 := by omega
    rcases h with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hw,h⟩)
  have h := congrArg Finset.card hU
  rw [card_union_of_disjoint hdis] at h
  have hq : (P.card:ℚ) + H.card = F.card := by exact_mod_cast h
  have he := four_weighted_capacity_identity hc hv
    (fun u e h => r44c_no_tight45 G hc hS hv h e)
  change clmzCharge G v = -2 + (F.card:ℚ)/3 + 2*(P.card:ℚ)/3 + (H.card:ℚ)/6 at he
  have hf : F.card = 4 := r94_quartic_full_card hc hS hv
  rw [hf] at he hq
  change clmzCharge G v = (P.card:ℚ)/2
  norm_num at he hq
  linarith

theorem r97_private_four_unique (w : V) (hw : w ∈ PrivateQuarticSupports G) :
    neighboursIn G (degreeClass G 4) w = 1 := by
  classical
  obtain ⟨_,hw7,z,hz,hL⟩ := mem_filter.mp hw
  have he : (degreeClass G 4).filter (G.Adj w) = {z} := by
    ext v
    rw [mem_singleton]
    constructor
    · intro hv
      obtain ⟨hv4,ev⟩ := mem_filter.mp hv
      have h := (mem_lowHits G w v).2 ⟨ev,by have := (mem_degreeClass G v 4).1 hv4; omega⟩
      rwa [hL,mem_singleton] at h
    · intro hv
      subst v
      have h : z ∈ lowHits G w := by rw [hL]; simp
      exact mem_filter.mpr ⟨(mem_degreeClass G z 4).2 hz,((mem_lowHits G w z).1 h).1⟩
  rw [r35c_neighboursIn_card,he,card_singleton]
  norm_num

theorem r97_quartic_charge_sum (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    (∑ v ∈ degreeClass G 4, clmzCharge G v) = ((PrivateQuarticSupports G).card:ℚ)/2 := by
  classical
  let Q := PrivateQuarticSupports G
  let A := degreeClass G 4
  have h (w : V) (hw : w ∈ Q) : neighboursIn G A w = 1 :=
    r97_private_four_unique w hw
  have hQ : edgesBetween G Q A = (Q.card:ℤ) := by
    unfold edgesBetween
    rw [sum_congr rfl h]
    simp
  have hpoint (v : V) (hv : v ∈ A) :
      clmzCharge G v = (neighboursIn G Q v:ℚ)/2 := by
    have hd := (mem_degreeClass G v 4).1 hv
    rw [r97_quartic_exact_charge hc hS hd,r40c_private_four_slots_eq G hd,r35c_neighboursIn_card]
    push_cast
    rfl
  change (∑ v ∈ A, clmzCharge G v) = (Q.card:ℚ)/2
  rw [sum_congr rfl hpoint,← sum_div]
  have he : (∑ v ∈ A, (neighboursIn G Q v:ℚ)) = (Q.card:ℚ) := by
    have hi := edgesBetween_comm G A Q
    rw [hQ] at hi
    unfold edgesBetween at hi
    exact_mod_cast hi
  rw [he]

theorem r97_mixed_exact (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {w : V} (hw : w ∈ MixedOwned G) :
    (lowHits G w).card = 2 ∧ neighboursIn G (FiveVertices G) w = 1 ∧
    neighboursIn G (Low G) w = 1 ∧ MixedCost G w = 1 := by
  classical
  obtain ⟨h7,hF,hL⟩ := mem_filter.mp hw
  have h7' := (mem_degreeClass G w 7).1 h7
  have hcL : 0 < ((Low G).filter (G.Adj w)).card := by
    rw [r35c_neighboursIn_card] at hL
    omega
  obtain ⟨v,hv⟩ := card_pos.mp hcL
  obtain ⟨hvL,e⟩ := mem_filter.mp hv
  have hv4 := (mem_filter.mp hvL).2
  have hv3 := r68_ordinary_min_degree hc hS v
  have hsplit := lowHits_split (G := G) w
  have hv4' : G.degree v = 4 := by
    by_contra hn
    have h3 : G.degree v = 3 := by omega
    have h := r68_cubic_neighbour_private hc hS h3 e.symm
    rw [h,card_singleton] at hsplit
    omega
  have hcap := r95_quartic_Q3_closed hc hS hv4' ((mem_fullNeighbours G v w).2 ⟨e.symm,h7'⟩)
  have h2 : (lowHits G w).card = 2 := by omega
  have hF1 : neighboursIn G (FiveVertices G) w = 1 := by omega
  have hL1 : neighboursIn G (Low G) w = 1 := by omega
  refine ⟨h2,hF1,hL1,?_⟩
  unfold MixedCost FiveCredit
  rw [hF1,h2]
  norm_num

theorem r97_double_exact (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {w : V} (hw : w ∈ DoubleFull G) :
    (lowHits G w).card = 2 ∧ neighboursIn G (FiveVertices G) w = 0 ∧
      neighboursIn G (Low G) w = 2 ∧
      ∀ v ∈ lowHits G w, G.degree v = 4 := by
  classical
  obtain ⟨h7,hL⟩ := mem_filter.mp hw
  have h7' := (mem_degreeClass G w 7).1 h7
  have hF : 0 ≤ neighboursIn G (FiveVertices G) w := by rw [r35c_neighboursIn_card]; positivity
  have hcL : 0 < ((Low G).filter (G.Adj w)).card := by
    rw [r35c_neighboursIn_card] at hL
    omega
  obtain ⟨v,hv⟩ := card_pos.mp hcL
  obtain ⟨hvL,e⟩ := mem_filter.mp hv
  have hv4 := (mem_filter.mp hvL).2
  have hv3 := r68_ordinary_min_degree hc hS v
  have hsplit := lowHits_split (G := G) w
  have hv4' : G.degree v = 4 := by
    by_contra hn
    have h3 : G.degree v = 3 := by omega
    have h := r68_cubic_neighbour_private hc hS h3 e.symm
    rw [h,card_singleton] at hsplit
    omega
  have hcap := r95_quartic_Q3_closed hc hS hv4' ((mem_fullNeighbours G v w).2 ⟨e.symm,h7'⟩)
  have h2 : (lowHits G w).card = 2 := by omega
  have hF0 : neighboursIn G (FiveVertices G) w = 0 := by omega
  have hL2 : neighboursIn G (Low G) w = 2 := by omega
  refine ⟨h2,hF0,hL2,?_⟩
  intro u hu
  obtain ⟨eu,hu5⟩ := (mem_lowHits G w u).1 hu
  have hu3 := r68_ordinary_min_degree hc hS u
  have hn3 : G.degree u ≠ 3 := by
    intro h
    have h' := r68_cubic_neighbour_private hc hS h eu.symm
    rw [h',card_singleton] at h2
    omega
  have hn5 : G.degree u ≠ 5 := by
    intro h
    have hm : u ∈ (FiveVertices G).filter (G.Adj w) := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,eu⟩
    have hpos := card_pos.mpr ⟨u,hm⟩
    rw [r35c_neighboursIn_card] at hF0
    omega
  omega

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r97_quartic_exact_charge
#print axioms Main7A2.AuditSpecial.MarkedBudget.r97_private_four_unique
#print axioms Main7A2.AuditSpecial.MarkedBudget.r97_quartic_charge_sum
#print axioms Main7A2.AuditSpecial.MarkedBudget.r97_mixed_exact
#print axioms Main7A2.AuditSpecial.MarkedBudget.r97_double_exact
