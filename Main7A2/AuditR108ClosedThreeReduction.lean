import Main7A2.AuditR107ClosedThreeBlock
import Main7A2.AuditR107ClosedTwoBlock
open Main7 Finset Main7.ProperEdgeColouring Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r108_three_no_all_full (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (h3 : B.card = 3)
    (hμ : (∑ y ∈ B, clmzCharge G y) ≤ 1) {y : V} (hy : y ∈ B) :
    (fullNeighbours G y).card ≠ 5 := by
  have he := (r107_three_block_profile hc hS hB h3 hμ hy).1
  have dy := (mem_filter.mp (hB.1 hy)).2
  have hn4 : ∀ a, G.Adj y a → G.degree a ≠ 4 := fun a e h => r44c_no_tight45 G hc hS h dy e.symm
  have hparts := r107_three_block_slot_partition hc hS hB h3 hy
  have hpartsQ : ((GoodFiveSlots G y).card:ℚ) + (MidFiveSlots G y).card = (fullNeighbours G y).card := by exact_mod_cast hparts
  have hid := r43c_ordinary_five_identity hc hS dy hn4
  have hg : (0:ℚ) ≤ (GoodFiveSlots G y).card := by positivity
  have hp : (0:ℚ) ≤ (PNeighbours G y).card := by positivity
  intro hf
  rw [he,hf] at hid
  rw [hf] at hpartsQ
  norm_num at hid hpartsQ
  linarith

theorem r108_three_uniform_exact (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (h3 : B.card = 3)
    (hμ : (∑ y ∈ B, clmzCharge G y) ≤ 1) :
    (∀ y ∈ B, (fullNeighbours G y).card = 3 ∧ (MidFiveSlots G y).card = 1) ∨
    (∀ y ∈ B, (fullNeighbours G y).card = 4 ∧ (MidFiveSlots G y).card = 4) := by
  rcases r107_three_block_uniform hc hS hB h3 hμ with h | h | h
  · exact .inl h
  · exact .inr h
  · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by omega)
    exact False.elim (r108_three_no_all_full hc hS hB h3 hμ hy (h y hy).1)

theorem r108_three_mid_common (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (h3 : B.card = 3)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    MidFiveSlots G x ⊆ (fullNeighbours G x).filter (G.Adj y) := by
  intro w hw
  have hm : w ∈ MidFiveSlots G y := by rw [← r107_three_block_mid_equal hc hS hB h3 hx hy]; exact hw
  exact mem_filter.mpr ⟨(mem_filter.mp hw).1,((mem_fullNeighbours G y w).1 (mem_filter.mp hm).1).1⟩

theorem r108_three_no_shared_six (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (h3 : B.card = 3)
    (hμ : (∑ y ∈ B, clmzCharge G y) ≤ 1) {x y s : V}
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y)
    (ds : G.degree s = 6) (ex : G.Adj x s) (ey : G.Adj y s) : False := by
  classical
  have dx := (mem_filter.mp (hB.1 hx)).2
  have dy := (mem_filter.mp (hB.1 hy)).2
  have hind : ¬ G.Adj x y := fun e => hB.2.1 x hx y e dy
  have hbound := r85_shared_six_common_nonfull_bound hc hS ex ey ds dx dy hxy hind
  have hpart := r68_five_six_full_partition hc dx
    (fun a e h => r44c_no_tight45 G hc hS h dx e.symm) (hB.2.1 x hx)
  have hsub : (G.neighborFinset x).filter (fun a => G.degree a = 6) ⊆
      (G.neighborFinset x).filter (fun a => G.degree a ≠ 7) := by
    intro a ha
    obtain ⟨ha,da⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha,by omega⟩
  have hle := card_le_card hsub
  have hmid := card_le_card (r108_three_mid_common hc hS hB h3 hx hy)
  rcases r108_three_uniform_exact hc hS hB h3 hμ with h | h
  · obtain ⟨hf,hm⟩ := h x hx
    omega
  · obtain ⟨hf,hm⟩ := h x hx
    omega

theorem r108_three_good_strong (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) {x w : V}
    (hx : x ∈ B) (hw : w ∈ GoodFiveSlots G x) (hp : PNeighbours G x = ∅)
    (hn : ∀ y ∈ B, y ≠ x → ¬ G.Adj y w) :
    ∃ z, z ≠ x ∧ G.Adj w z ∧ G.degree z = 4 := by
  classical
  have dx := (mem_filter.mp (hB.1 hx)).2
  have hwF := (mem_filter.mp hw).1
  obtain ⟨e,dw⟩ := (mem_fullNeighbours G x w).1 hwF
  have hxL := (mem_lowHits G w x).2 ⟨e.symm,by omega⟩
  have hnot : lowHits G w ≠ {x} := by
    intro he
    have hm := (r106_private_slot_iff dx hwF).2 he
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
    exact hn z (hB.2.2 x hx w hwF z hz he) hzx ez.symm
  exact ⟨z,hzx,ez,by omega⟩

theorem r108_three_common_pair_exists (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (h3 : B.card = 3)
    (hμ : (∑ y ∈ B, clmzCharge G y) ≤ 1) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ 2 ≤ ((fullNeighbours G x).filter (G.Adj y)).card := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨y,hy,hyn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x}:Finset V).card < B.card by simp; omega)
  have hxy : x ≠ y := fun he => hyn (by simp [← he])
  rcases r108_three_uniform_exact hc hS hB h3 hμ with h | h
  · obtain ⟨hf,hm⟩ := h x hx
    obtain ⟨_,hp,hprofile⟩ := r107_three_block_profile hc hS hB h3 hμ hx
    have hgood : (GoodFiveSlots G x).card = 2 := by
      have hh := r107_three_block_slot_partition hc hS hB h3 hx
      omega
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (GoodFiveSlots G x).card by omega)
    obtain ⟨v,hv,hvn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({w}:Finset V).card < (GoodFiveSlots G x).card by simp; omega)
    by_contra hn
    have no_other {u : V} (hu : u ∈ GoodFiveSlots G x) :
        ∀ a ∈ B, a ≠ x → ¬ G.Adj a u := by
      intro a ha hax ea
      let C := (fullNeighbours G x).filter (G.Adj a)
      have huC : u ∈ C := mem_filter.mpr ⟨(mem_filter.mp hu).1,ea⟩
      have hsub := r108_three_mid_common hc hS hB h3 hx ha
      have hun : u ∉ MidFiveSlots G x := by
        intro hu'
        have h1 := (mem_filter.mp hu).2.1
        have h2 := (mem_filter.mp hu').2.1
        omega
      have hsub' : insert u (MidFiveSlots G x) ⊆ C := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact huC
        · exact hsub hz
      have hcard := card_le_card hsub'
      rw [card_insert_of_notMem hun,hm] at hcard
      exact hn ⟨x,hx,a,ha,hax.symm,by omega⟩
    obtain ⟨z,hzx,ez,dz⟩ := r108_three_good_strong hc hS hB hx hw hp (no_other hw)
    obtain ⟨u,hux,eu,du⟩ := r108_three_good_strong hc hS hB hx hv hp (no_other hv)
    exact r106_double_strong_exclusion hc hS (mem_filter.mp (hB.1 hx)).2
      (hB.2.1 x hx) hf (mem_filter.mp hw).1 (mem_filter.mp hv).1
      (fun he => hvn (by simp [he])) ez eu hzx hux (by omega) (by omega)
  · have hh := card_le_card (r108_three_mid_common hc hS hB h3 hx hy)
    exact ⟨x,hx,y,hy,hxy,by have := (h x hx).2; omega⟩

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r108_three_no_all_full
#print axioms Main7A2.AuditSpecial.MarkedBudget.r108_three_uniform_exact
#print axioms Main7A2.AuditSpecial.MarkedBudget.r108_three_mid_common
#print axioms Main7A2.AuditSpecial.MarkedBudget.r108_three_no_shared_six
#print axioms Main7A2.AuditSpecial.MarkedBudget.r108_three_good_strong
#print axioms Main7A2.AuditSpecial.MarkedBudget.r108_three_common_pair_exists
