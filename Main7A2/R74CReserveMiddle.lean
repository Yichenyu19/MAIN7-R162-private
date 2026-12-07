import Main7A2.R74CReservePhysical
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.ReserveObstruction
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {q q' : V} {ι : Type*} [Fintype ι] (P : ReserveObstruction G q q' ι)

theorem blocks_lower (m : ℕ) (hm : ∀ i, m ≤ (P.blocks i).card) :
    Fintype.card ι * m ≤ P.union.card := by
  rw [P.card_union]
  simpa using sum_le_sum (s := (univ : Finset ι)) (fun i _ => hm i)

theorem block_upper (m : ℕ) (hm : ∀ i, m ≤ (P.blocks i).card) (i : ι) :
    (P.blocks i).card + (Fintype.card ι-1)*m ≤ P.union.card := by
  have hs := sum_le_sum (s := (univ : Finset ι).erase i) (fun j _ => hm j)
  simp only [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ i),card_univ] at hs
  have he := sum_erase_add (f := fun j => (P.blocks j).card) univ (mem_univ i)
  rw [← P.card_union] at he
  omega

theorem block_subset (i : ι) : P.blocks i ⊆ P.union :=
  fun v hv => P.mem_union_iff.mpr ⟨i,hv⟩

theorem full_cover (h : P.shore.card+P.union.card=Fintype.card V) :
    P.shore ∪ P.union=univ := by
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_union_of_disjoint P.union_disjoint.symm,card_univ,h]

theorem block_min_three (hmin : ∀ v, 5 ≤ G.degree v)
    (hz : P.shore.card≤4) : ∀ i, 3≤(P.blocks i).card := by
  intro i
  obtain ⟨v,hv⟩ := card_pos.mp (P.block_pos i)
  have hd := P.degree_bound hv
  obtain ⟨k,hk⟩ := P.odd i
  have hh := hmin v
  omega

theorem block_min_five (hmin : ∀ v, 5 ≤ G.degree v)
    (hz : P.shore.card≤3) (hb : ∃ b, G.Adj q b ∧ G.degree b=5) :
    ∀ i, 5≤(P.blocks i).card := by
  intro i
  have h3 := P.block_min_three hmin (by omega) i
  obtain ⟨k,hk⟩ := P.odd i
  by_contra hn
  have hc3 : (P.blocks i).card=3 := by omega
  have hs : P.blocks i ⊆ P.union.filter (fun v => G.degree v=5) := by
    intro v hv
    have hd := P.degree_bound hv
    have hm := hmin v
    exact mem_filter.mpr ⟨P.block_subset i hv,by omega⟩
  have hh := card_le_card hs
  have hcap := P.five_union_cap hb
  omega

/-- Shore size three is the manuscript's s=1 case. -/
theorem shore_three_impossible (hmin : ∀ v, 5 ≤ G.degree v)
    (hn : Fintype.card V≤13) (ha : 2≤(degreeClass G 5).card)
    (ha2 : (degreeClass G 5).card=2 → Fintype.card V=9)
    (hq : G.degree q=7) (hq' : G.degree q'=7) (hne : q≠q')
    (hb : ∃ b, G.Adj q b ∧ G.degree b=5) (hz : P.shore.card=3) : False := by
  have hc := P.count
  have hU := P.blocks_lower 5 (P.block_min_five hmin (by omega) hb)
  have ht := P.total_bound
  have hn13 : Fintype.card V=13 := by omega
  have he := P.full_cover (by omega)
  have hcap := P.five_union_cap hb
  have hs : degreeClass G 5 ⊆ (P.shore.erase q).erase q' ∪
      P.union.filter (fun v => G.degree v=5) := by
    intro v hv
    have hv5 := (mem_degreeClass G v 5).1 hv
    have hm : v ∈ P.shore ∪ P.union := by rw [he]; exact mem_univ _
    rcases mem_union.mp hm with hvZ | hvU
    · exact mem_union_left _ (mem_erase.mpr ⟨by intro h; rw [h,hq'] at hv5; omega,
        mem_erase.mpr ⟨by intro h; rw [h,hq] at hv5; omega,hvZ⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hvU,hv5⟩)
  have hh := card_le_card hs
  have hu := card_union_le ((P.shore.erase q).erase q') (P.union.filter (fun v => G.degree v=5))
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,P.right_mem⟩),card_erase_of_mem P.left_mem,hz] at hu
  have h2 : (degreeClass G 5).card=2 := by omega
  have := ha2 h2
  omega

/-- Shore size four is the manuscript's s=2 case. -/
theorem shore_four_impossible (hc : SevenCritical G) (hS : defectSum G≤2)
    (hmin : ∀ v, 5≤G.degree v) (hn : Fintype.card V≤13)
    (ha : 2≤(degreeClass G 5).card)
    (ha2 : (degreeClass G 5).card=2 → Fintype.card V=9)
    (hz : P.shore.card=4) : False := by
  have hcount := P.count
  have hm := P.block_min_three hmin (by omega)
  have hU := P.blocks_lower 3 hm
  have ht := P.total_bound
  have hn13 : Fintype.card V=13 := by omega
  have he := P.full_cover (by omega)
  have hsub : degreeClass G 7 ⊆ P.shore := by
    intro v hv
    have hv7 := (mem_degreeClass G v 7).1 hv
    have h : v ∈ P.shore ∪ P.union := by rw [he]; exact mem_univ _
    rcases mem_union.mp h with h | h
    · exact h
    · obtain ⟨i,hi⟩ := P.mem_union_iff.mp h
      have hh := P.block_upper 3 hm i
      have hd := P.degree_bound hi
      omega
  have hh := card_le_card hsub
  have hQ := r72c_full_class_count hc hS hmin
  have h2 : (degreeClass G 5).card=2 := by omega
  have := ha2 h2
  omega

def singletonIndices : Finset ι := univ.filter (fun i => (P.blocks i).card=1)
def singletonUnion : Finset V := P.singletonIndices.biUnion P.blocks

theorem singleton_card : P.singletonUnion.card=P.singletonIndices.card := by
  unfold singletonUnion
  rw [card_biUnion (fun i _ j _ hij => P.disjoint hij)]
  calc
    _ = ∑ _i ∈ P.singletonIndices, (1:ℕ) := by
      apply sum_congr rfl
      intro i hi
      exact (mem_filter.mp hi).2
    _ = _ := by simp

theorem singleton_mem {v : V} (hv : v ∈ P.singletonUnion) :
    ∃ i, v ∈ P.blocks i ∧ (P.blocks i).card=1 := by
  obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
  exact ⟨i,hv,(mem_filter.mp hi).2⟩

theorem singleton_budget :
    P.singletonIndices.card+3*(Fintype.card ι-P.singletonIndices.card)≤P.union.card := by
  classical
  let L := P.singletonIndices
  have hL : L ⊆ (univ : Finset ι) := subset_univ _
  have hs := sum_sdiff (f := fun i => (P.blocks i).card) hL
  rw [← P.card_union] at hs
  have hones : ∑ i ∈ L, (P.blocks i).card=L.card := by
    calc
      _ = ∑ _i ∈ L, (1:ℕ) := sum_congr rfl (fun i hi => (mem_filter.mp hi).2)
      _ = _ := by simp
  have hp (i : ι) (hi : i ∈ (univ : Finset ι) \ L) : 3≤(P.blocks i).card := by
    have hne : (P.blocks i).card≠1 := fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨k,hk⟩ := P.odd i
    omega
  have hthree := sum_le_sum (s := (univ : Finset ι) \ L) hp
  simp only [sum_const,smul_eq_mul,card_sdiff_of_subset hL,card_univ] at hthree
  change L.card+3*(Fintype.card ι-L.card)≤P.union.card
  omega

/-- Shore size five is the manuscript's s=3 case. -/
theorem shore_five_impossible (hmin : ∀ v, 5≤G.degree v)
    (hn : Fintype.card V≤13) (hb : ∃ b, G.Adj q b ∧ G.degree b=5)
    (hz : P.shore.card=5) : False := by
  have hsub : P.singletonUnion ⊆ P.union.filter (fun v => G.degree v=5) := by
    intro v hv
    obtain ⟨i,hi,hc⟩ := P.singleton_mem hv
    have hd := P.degree_bound hi
    have h := hmin v
    exact mem_filter.mpr ⟨P.block_subset i hi,by omega⟩
  have hh := card_le_card hsub
  rw [P.singleton_card] at hh
  have hcap := P.five_union_cap hb
  have h := P.singleton_budget
  have ht := P.total_bound
  have hc := P.count
  omega

/-- Shore size seven is the exceptional independent six-set. -/
theorem shore_seven_impossible (hn : Fintype.card V≤13)
    (hb : ∃ b, G.Adj q b ∧ G.degree b=5)
    (hchoose : Fintype.card V=13 → ∀ B, ReserveSixSet G q B → q'∈B)
    (hz : P.shore.card=7) : False := by
  have hc := P.count
  have hm (i : ι) : 1≤(P.blocks i).card := P.block_pos i
  have hU := P.blocks_lower 1 hm
  have ht := P.total_bound
  have hn13 : Fintype.card V=13 := by omega
  have hU6 : P.union.card=6 := by omega
  have hsingle (i : ι) : (P.blocks i).card=1 := by
    have h := P.block_upper 1 hm i
    have h' := hm i
    omega
  have hind (v : V) (hv : v ∈ P.union) (w : V) (hw : w ∈ P.union) : ¬ G.Adj v w := by
    obtain ⟨i,hi⟩ := P.mem_union_iff.mp hv
    intro e
    rcases P.closed i v hi w e with h | h
    · exact disjoint_left.mp P.union_disjoint hw h
    · have he := card_le_one.mp (show (P.blocks i).card≤1 by rw [hsingle i]) v hi w h
      exact e.ne he
  have hB : ReserveSixSet G q P.union :=
    ⟨hU6,fun h => disjoint_left.mp P.union_disjoint h P.left_mem,hind,P.five_union_cap hb⟩
  exact disjoint_left.mp P.union_disjoint (hchoose hn13 _ hB) P.right_mem

end Main7A2.ReserveObstruction
#print axioms Main7A2.ReserveObstruction.shore_three_impossible
#print axioms Main7A2.ReserveObstruction.shore_four_impossible
#print axioms Main7A2.ReserveObstruction.shore_five_impossible
#print axioms Main7A2.ReserveObstruction.shore_seven_impossible
