import Main7A2.R40CSixQuarticUnique
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

def PrivateQuarticOwners : Finset V :=
  (degreeClass G 4).filter (fun v => (PrivateFourSlots G v).Nonempty)

def PrivateQuarticSix : Finset V :=
  (degreeClass G 6).filter (fun s => ∃ v ∈ PrivateQuarticOwners G, G.Adj v s)

theorem r40c_private_four_slots_eq {v : V} (hv : G.degree v = 4) :
    PrivateFourSlots G v = (PrivateQuarticSupports G).filter (G.Adj v) := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨hwF,hL⟩ := mem_filter.mp hw
    obtain ⟨e,hw7⟩ := (mem_fullNeighbours G v w).1 hwF
    have hm := (mem_lowHits G w v).2 ⟨e.symm,by omega⟩
    have hsub : ({v} : Finset V) ⊆ lowHits G w := singleton_subset_iff.mpr hm
    have he : lowHits G w = {v} :=
      (eq_of_subset_of_card_le hsub (by rw [hL,card_singleton])).symm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw7,v,hv,he⟩,e⟩
  · intro hw
    obtain ⟨hwQ,e⟩ := mem_filter.mp hw
    obtain ⟨_,hw7,z,hz,hL⟩ := mem_filter.mp hwQ
    have hm := (mem_lowHits G w v).2 ⟨e.symm,by omega⟩
    rw [hL,mem_singleton] at hm
    exact mem_filter.mpr ⟨(mem_fullNeighbours G v w).2 ⟨e,hw7⟩,by rw [hL,card_singleton]⟩

theorem r40c_quartic_support_unique_owner {w : V} (hw : w ∈ PrivateQuarticSupports G) :
    ((PrivateQuarticOwners G).filter (G.Adj w)).card = 1 := by
  classical
  obtain ⟨_,hw7,z,hz,hL⟩ := mem_filter.mp hw
  have hm : z ∈ lowHits G w := by rw [hL]; simp
  have e := ((mem_lowHits G w z).1 hm).1
  have hzP : (PrivateFourSlots G z).Nonempty := ⟨w,mem_filter.mpr
    ⟨(mem_fullNeighbours G z w).2 ⟨e.symm,hw7⟩,by rw [hL,card_singleton]⟩⟩
  have he : (PrivateQuarticOwners G).filter (G.Adj w) = {z} := by
    ext v
    rw [mem_singleton]
    constructor
    · intro hv
      obtain ⟨hvO,ev⟩ := mem_filter.mp hv
      have hv4 := (mem_degreeClass G v 4).1 (mem_filter.mp hvO).1
      have hh := (mem_lowHits G w v).2 ⟨ev,by omega⟩
      rw [hL,mem_singleton] at hh
      exact hh
    · intro h
      subst v
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_degreeClass G z 4).2 hz,hzP⟩,e⟩
  rw [he,card_singleton]

theorem r40c_quartic_support_count (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 2)
    (hgap : (clmzC G).card ≤ 2*(ActualFiveReceivers G).card + 1) :
    (PrivateQuarticSupports G).card = 2*(PrivateQuarticOwners G).card := by
  classical
  let O := PrivateQuarticOwners G
  let Q := PrivateQuarticSupports G
  have hO : edgesBetween G O Q = 2*(O.card : ℤ) := by
    unfold edgesBetween
    have h (v : V) (hv : v ∈ O) : neighboursIn G Q v = 2 := by
      obtain ⟨hv4,hp⟩ := mem_filter.mp hv
      have hv4' := (mem_degreeClass G v 4).1 hv4
      have he := (r40c_private_four_gap_one_two_full G hc hS hC hz hgap hv4' hp).2
      rw [r35c_neighboursIn_card,← r40c_private_four_slots_eq G hv4',he]
      norm_num
    rw [sum_congr rfl h]
    simp [mul_comm]
  have hQ : edgesBetween G Q O = (Q.card : ℤ) := by
    unfold edgesBetween
    have h (w : V) (hw : w ∈ Q) : neighboursIn G O w = 1 := by
      rw [r35c_neighboursIn_card]
      exact_mod_cast r40c_quartic_support_unique_owner G hw
    rw [sum_congr rfl h]
    simp
  have he := edgesBetween_comm G O Q
  change Q.card = 2*O.card
  omega

theorem r40c_owner_six_count_local (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 2)
    (hgap : (clmzC G).card ≤ 2*(ActualFiveReceivers G).card + 1)
    {v : V} (hv : v ∈ PrivateQuarticOwners G) :
    ((PrivateQuarticSix G).filter (G.Adj v)).card = 2 := by
  classical
  obtain ⟨hv4,hp⟩ := mem_filter.mp hv
  have hd := (mem_degreeClass G v 4).1 hv4
  obtain ⟨hf,_⟩ := r40c_private_four_gap_one_two_full G hc hS hC hz hgap hd hp
  let N := G.neighborFinset v
  let F := fullNeighbours G v
  have hN : N.card = 4 := by
    change (G.neighborFinset v).card = 4
    rw [SimpleGraph.card_neighborFinset_eq_degree,hd]
  have hFN : F ⊆ N := by
    intro u hu
    exact (G.mem_neighborFinset v u).2 ((mem_fullNeighbours G v u).1 hu).1
  have he : (PrivateQuarticSix G).filter (G.Adj v) = N \ F := by
    ext s
    constructor
    · intro hs
      obtain ⟨hsS,e⟩ := mem_filter.mp hs
      have hs6 := (mem_degreeClass G s 6).1 (mem_filter.mp hsS).1
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset v s).2 e,fun h => by
        have h7 := ((mem_fullNeighbours G v s).1 h).2
        omega⟩
    · intro hs
      obtain ⟨hsN,hsF⟩ := mem_sdiff.mp hs
      have e := (G.mem_neighborFinset v s).1 hsN
      have hsum := critical_adj_degree_sum G hc e
      have hmax := hc.max_degree_le s
      have hn7 : G.degree s ≠ 7 := fun h => hsF ((mem_fullNeighbours G v s).2 ⟨e,h⟩)
      have hn5 : G.degree s ≠ 5 := by
        intro h
        have hh := r62_two_clean_tight45_requires_gap hc hS hz hd h e
        omega
      have hs6 : G.degree s = 6 := by omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_degreeClass G s 6).2 hs6,v,hv,e⟩,e⟩
  rw [he,card_sdiff_of_subset hFN,hN]
  change F.card = 2 at hf
  omega

theorem r40c_six_unique_owner (hc : SevenCritical G)
    (hz : (ActualClean G).card = 2)
    {s : V} (hs : s ∈ PrivateQuarticSix G) :
    ((PrivateQuarticOwners G).filter (G.Adj s)).card = 1 := by
  classical
  obtain ⟨hs6,v,hv,evs⟩ := mem_filter.mp hs
  have h6 := (mem_degreeClass G s 6).1 hs6
  have hv4 := (mem_degreeClass G v 4).1 (mem_filter.mp hv).1
  have he : (PrivateQuarticOwners G).filter (G.Adj s) = {v} := by
    ext u
    rw [mem_singleton]
    constructor
    · intro hu
      obtain ⟨huO,esu⟩ := mem_filter.mp hu
      have hu4 := (mem_degreeClass G u 4).1 (mem_filter.mp huO).1
      by_contra h
      exact r40c_six_no_two_quartics hc hz hv4 hu4 h6 (fun h' => h h'.symm) evs esu.symm
    · intro h
      subst u
      exact mem_filter.mpr ⟨hv,evs.symm⟩
  rw [he,card_singleton]

theorem r40c_quartic_six_count (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 2)
    (hgap : (clmzC G).card ≤ 2*(ActualFiveReceivers G).card + 1) :
    (PrivateQuarticSix G).card = 2*(PrivateQuarticOwners G).card := by
  classical
  let O := PrivateQuarticOwners G
  let S := PrivateQuarticSix G
  have hO : edgesBetween G O S = 2*(O.card : ℤ) := by
    unfold edgesBetween
    have h (v : V) (hv : v ∈ O) : neighboursIn G S v = 2 := by
      rw [r35c_neighboursIn_card]
      exact_mod_cast r40c_owner_six_count_local G hc hS hC hz hgap hv
    rw [sum_congr rfl h]
    simp [mul_comm]
  have hS' : edgesBetween G S O = (S.card : ℤ) := by
    unfold edgesBetween
    have h (s : V) (hs : s ∈ S) : neighboursIn G O s = 1 := by
      rw [r35c_neighboursIn_card]
      exact_mod_cast r40c_six_unique_owner G hc hz hs
    rw [sum_congr rfl h]
    simp
  have he := edgesBetween_comm G O S
  change S.card = 2*O.card
  omega

end Main7A2
#print axioms Main7A2.r40c_private_four_slots_eq
#print axioms Main7A2.r40c_quartic_support_unique_owner
#print axioms Main7A2.r40c_quartic_support_count
#print axioms Main7A2.r40c_owner_six_count_local
#print axioms Main7A2.r40c_six_unique_owner
#print axioms Main7A2.r40c_quartic_six_count
