import Main7A2.AuditR105StrongGeometryFinish
open Main7 Finset Main7.ProperEdgeColouring Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The closure concerns only full supports of the specified block,
not the number of five vertices in the whole graph. -/
def ClosedFiveBlock (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : Prop :=
  B ⊆ FiveVertices G ∧
  (∀ y ∈ B, ∀ a, G.Adj y a → G.degree a ≠ 5) ∧
  (∀ y ∈ B, ∀ w ∈ fullNeighbours G y, ∀ a ∈ lowHits G w,
    G.degree a = 5 → a ∈ B)

theorem r106_closed_low_subset (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) {y w : V} (hy : y ∈ B)
    (hw : w ∈ fullNeighbours G y) (hn : 3 ≤ (lowHits G w).card) :
    lowHits G w ⊆ B := by
  classical
  obtain ⟨e,dw⟩ := (mem_fullNeighbours G y w).1 hw
  intro a ha
  obtain ⟨ea,da⟩ := (mem_lowHits G w a).1 ha
  have hm := r68_ordinary_min_degree hc hS a
  have hn3 : G.degree a ≠ 3 := by
    intro h
    have hh := r68_cubic_neighbour_private hc hS h ea.symm
    rw [hh,card_singleton] at hn
    omega
  have hn4 : G.degree a ≠ 4 := by
    intro h
    have hh := r95_quartic_Q3_closed hc hS h ((mem_fullNeighbours G a w).2 ⟨ea.symm,dw⟩)
    omega
  exact hB.2.2 y hy w hw a ha (by omega)

theorem r106_closed_support_bound (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (hb : B.card ≤ 2)
    {y w : V} (hy : y ∈ B) (hw : w ∈ fullNeighbours G y) :
    (lowHits G w).card ≤ 2 := by
  by_contra hn
  have hh := card_le_card (r106_closed_low_subset hc hS hB hy hw (by omega))
  omega

theorem r106_closed_small_charge (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (hb : B.card ≤ 2)
    {y : V} (hy : y ∈ B) :
    clmzCharge G y = -1 + ((fullNeighbours G y).card:ℚ)/2 +
      ((PNeighbours G y).card:ℚ)/2 := by
  classical
  have dy := (mem_filter.mp (hB.1 hy)).2
  have hG : GoodFiveSlots G y = fullNeighbours G y := by
    ext w
    constructor
    · exact fun hw => (mem_filter.mp hw).1
    · intro hw
      exact mem_filter.mpr ⟨hw,r106_closed_support_bound hc hS hB hb hy hw,
        by simp [r67_C_empty_low_excess hc hS]⟩
  have hM : MidFiveSlots G y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have h := r106_closed_support_bound hc hS hB hb hy (mem_filter.mp hw).1
    have hh := (mem_filter.mp hw).2.1
    omega
  have h := r43c_ordinary_five_identity hc hS dy
    (fun w e h => r44c_no_tight45 G hc hS h dy e.symm)
  rw [hG,hM,card_empty] at h
  norm_num at h
  linarith

theorem r106_private_slot_iff {y w : V} (hy : G.degree y = 5)
    (hw : w ∈ fullNeighbours G y) : w ∈ PNeighbours G y ↔ lowHits G w = {y} := by
  classical
  obtain ⟨e,dw⟩ := (mem_fullNeighbours G y w).1 hw
  constructor
  · intro h
    obtain ⟨hp,_⟩ := mem_filter.mp h
    obtain ⟨_,_,a,_,ha⟩ := mem_filter.mp hp
    have hyL := (mem_lowHits G w y).2 ⟨e.symm,by omega⟩
    rw [ha,mem_singleton] at hyL
    exact hyL.symm ▸ ha
  · intro h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dw,y,hy,h⟩,e⟩

theorem r106_private_subset (y : V) : PNeighbours G y ⊆ fullNeighbours G y := by
  intro w hw
  obtain ⟨hp,e⟩ := mem_filter.mp hw
  exact (mem_fullNeighbours G y w).2 ⟨e,(mem_filter.mp hp).2.1⟩

theorem r106_singleton_strong (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y w : V} (hB : ClosedFiveBlock G {y}) (hw : w ∈ fullNeighbours G y)
    (hn : w ∉ PNeighbours G y) :
    ∃ z, z ≠ y ∧ G.Adj w z ∧ G.degree z = 4 := by
  classical
  have hy : y ∈ ({y}:Finset V) := by simp
  have dy := (mem_filter.mp (hB.1 hy)).2
  obtain ⟨e,dw⟩ := (mem_fullNeighbours G y w).1 hw
  have hyL := (mem_lowHits G w y).2 ⟨e.symm,by omega⟩
  have hnot : lowHits G w ≠ {y} := fun h => hn ((r106_private_slot_iff dy hw).2 h)
  have hcard : 1 < (lowHits G w).card := by
    by_contra hh
    have he := eq_of_subset_of_card_le (singleton_subset_iff.mpr hyL)
      (show (lowHits G w).card ≤ ({y}:Finset V).card by simp; omega)
    exact hnot he.symm
  obtain ⟨z,hz,hzy⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y}:Finset V).card < (lowHits G w).card by simp; omega)
  have hzY : z ≠ y := fun h => hzy (by simp [h])
  obtain ⟨ez,dz⟩ := (mem_lowHits G w z).1 hz
  have hm := r68_ordinary_min_degree hc hS z
  have hn3 : G.degree z ≠ 3 := by
    intro h
    have hh := r68_cubic_neighbour_private hc hS h ez.symm
    rw [hh,card_singleton] at hcard
    omega
  have hn5 : G.degree z ≠ 5 := fun h => hzY (mem_singleton.mp (hB.2.2 y hy w hw z hz h))
  exact ⟨z,hzY,ez,by omega⟩

theorem r106_closed_small_half (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (hb : B.card ≤ 2)
    {y : V} (hy : y ∈ B) : (1/2:ℚ) ≤ clmzCharge G y := by
  have h := r106_closed_small_charge hc hS hB hb hy
  have hq := r94_five_quarter hc hS (mem_filter.mp (hB.1 hy)).2
  have hN : 3 ≤ (fullNeighbours G y).card + (PNeighbours G y).card := by
    by_contra hn
    have hh : ((fullNeighbours G y).card:ℚ) + (PNeighbours G y).card ≤ 2 := by
      exact_mod_cast (show (fullNeighbours G y).card + (PNeighbours G y).card ≤ 2 by omega)
    linarith
  have hh : (3:ℚ) ≤ (fullNeighbours G y).card + (PNeighbours G y).card := by exact_mod_cast hN
  linarith

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r106_closed_low_subset
#print axioms Main7A2.AuditSpecial.MarkedBudget.r106_closed_support_bound
#print axioms Main7A2.AuditSpecial.MarkedBudget.r106_closed_small_charge
#print axioms Main7A2.AuditSpecial.MarkedBudget.r106_private_slot_iff
#print axioms Main7A2.AuditSpecial.MarkedBudget.r106_singleton_strong
#print axioms Main7A2.AuditSpecial.MarkedBudget.r106_closed_small_half
