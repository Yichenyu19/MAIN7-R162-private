import Main7A2.AuditR106ClosedBlockProfiles
import Main7A2.AuditR85R66SharedSixJointBound
open Main7 Finset Main7.ProperEdgeColouring Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r107_two_block_strong (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y w : V} (hB : ClosedFiveBlock G {x,y}) (hw : w ∈ fullNeighbours G x)
    (hp : PNeighbours G x = ∅) (hn : ¬ G.Adj y w) :
    ∃ z, z ≠ x ∧ G.Adj w z ∧ G.degree z = 4 := by
  classical
  have hx : x ∈ ({x,y}:Finset V) := by simp
  have dx := (mem_filter.mp (hB.1 hx)).2
  obtain ⟨e,dw⟩ := (mem_fullNeighbours G x w).1 hw
  have hxL := (mem_lowHits G w x).2 ⟨e.symm,by omega⟩
  have hnot : lowHits G w ≠ {x} := by
    intro he
    have hm := (r106_private_slot_iff dx hw).2 he
    rw [hp] at hm
    exact notMem_empty w hm
  have hc' : 1 < (lowHits G w).card := by
    by_contra hh
    exact hnot (eq_of_subset_of_card_le (singleton_subset_iff.mpr hxL)
      (show (lowHits G w).card ≤ ({x}:Finset V).card by simp; omega)).symm
  obtain ⟨z,hz,hzn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x}:Finset V).card < (lowHits G w).card by simp; omega)
  have hzx : z ≠ x := fun he => hzn (by simp [he])
  obtain ⟨ez,dz⟩ := (mem_lowHits G w z).1 hz
  have hmin := r68_ordinary_min_degree hc hS z
  have hn3 : G.degree z ≠ 3 := by
    intro he
    have hh := r68_cubic_neighbour_private hc hS he ez.symm
    rw [hh,card_singleton] at hc'
    omega
  have hn5 : G.degree z ≠ 5 := by
    intro he
    have hm := hB.2.2 x hx w hw z hz he
    simp only [mem_insert,mem_singleton] at hm
    exact hn (hm.resolve_left hzx ▸ ez.symm)
  exact ⟨z,hzx,ez,by omega⟩

theorem r107_two_block_common_ge_two (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y : V} (hxy : x ≠ y) (hB : ClosedFiveBlock G {x,y})
    (hμ : clmzCharge G x + clmzCharge G y ≤ 1) :
    2 ≤ ((fullNeighbours G x).filter (G.Adj y)).card := by
  classical
  have hsum : (∑ a ∈ ({x,y}:Finset V), clmzCharge G a) ≤ 1 := by rw [sum_pair hxy]; exact hμ
  obtain ⟨_,hf,hp,_⟩ := r106_two_block_half hc hS hB (card_pair hxy) hsum (show x ∈ ({x,y}:Finset V) by simp)
  let C := (fullNeighbours G x).filter (G.Adj y)
  let D := (fullNeighbours G x).filter (fun a => ¬ G.Adj y a)
  have hpart : C.card + D.card = (fullNeighbours G x).card := by
    have hU : C ∪ D = fullNeighbours G x := by
      ext a
      simp only [C,D,mem_union,mem_filter]
      tauto
    have hd : Disjoint C D := by
      apply disjoint_left.mpr
      intro a ha hb
      exact (mem_filter.mp hb).2 (mem_filter.mp ha).2
    rw [← card_union_of_disjoint hd,hU]
  by_contra hn
  have hD : 2 ≤ D.card := by change ¬ 2 ≤ C.card at hn; omega
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨v,hv,hvn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({w}:Finset V).card < D.card by simp; omega)
  have hwF := (mem_filter.mp hw).1
  have hvF := (mem_filter.mp hv).1
  obtain ⟨z,hzx,ez,dz⟩ := r107_two_block_strong hc hS hB hwF hp (mem_filter.mp hw).2
  obtain ⟨u,hux,eu,du⟩ := r107_two_block_strong hc hS hB hvF hp (mem_filter.mp hv).2
  have hx : x ∈ ({x,y}:Finset V) := by simp
  exact r106_double_strong_exclusion hc hS (mem_filter.mp (hB.1 hx)).2
    (hB.2.1 x hx) hf hwF hvF (fun he => hvn (by simp [he])) ez eu hzx hux (by omega) (by omega)

theorem r107_two_block_no_shared_six (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y : V} (hxy : x ≠ y) (hB : ClosedFiveBlock G {x,y})
    (hμ : clmzCharge G x + clmzCharge G y ≤ 1)
    {s : V} (ds : G.degree s = 6) (ex : G.Adj x s) (ey : G.Adj y s) : False := by
  classical
  have hx : x ∈ ({x,y}:Finset V) := by simp
  have hy : y ∈ ({x,y}:Finset V) := by simp
  have dx := (mem_filter.mp (hB.1 hx)).2
  have dy := (mem_filter.mp (hB.1 hy)).2
  have hsum : (∑ a ∈ ({x,y}:Finset V), clmzCharge G a) ≤ 1 := by rw [sum_pair hxy]; exact hμ
  obtain ⟨_,_,_,h6⟩ := r106_two_block_half hc hS hB (card_pair hxy) hsum hx
  have hind : ¬ G.Adj x y := fun e => hB.2.1 x hx y e dy
  have hcommon := r107_two_block_common_ge_two hc hS hxy hB hμ
  have hbound := r85_shared_six_common_nonfull_bound hc hS ex ey ds dx dy hxy hind
  have hsub : (G.neighborFinset x).filter (fun a => G.degree a = 6) ⊆
      (G.neighborFinset x).filter (fun a => G.degree a ≠ 7) := by
    intro a ha
    obtain ⟨ha,da⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha,by omega⟩
  have hle := card_le_card hsub
  omega

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r107_two_block_strong
#print axioms Main7A2.AuditSpecial.MarkedBudget.r107_two_block_common_ge_two
#print axioms Main7A2.AuditSpecial.MarkedBudget.r107_two_block_no_shared_six
