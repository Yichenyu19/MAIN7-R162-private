import Main7A2.AuditR74PhysicalMarkedTriple
import Main7A2.AuditR74FourCubicCounting
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def MarkedCubicSupports (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (privateCubicSupports G).filter (fun w => ∃ s ∈ MarkedSix G, G.Adj w s)

theorem r74_cubic_owner_marked_le_two (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) {x : V} (hx : G.degree x = 3) :
    neighboursIn G (MarkedCubicSupports G) x ≤ 2 := by
  classical
  let N := G.neighborFinset x
  let T := (MarkedCubicSupports G).filter (G.Adj x)
  have hN : N.card = 3 := by simpa [N] using hx
  have hsub : T ⊆ N := by
    intro w hw
    exact (G.mem_neighborFinset x w).2 (mem_filter.mp hw).2
  rw [r35c_neighboursIn_card]
  change (T.card:ℤ) ≤ 2
  by_contra hn
  have he : T = N := eq_of_subset_of_card_le hsub (by omega)
  let E : Fin 3 ≃ {v : V // v ∈ N} :=
    Fintype.equivOfCardEq (by simp [hN])
  let sup (i : Fin 3) : V := (E i).val
  have es (i : Fin 3) : G.Adj x (sup i) := (G.mem_neighborFinset x _).1 (E i).property
  have ht (i : Fin 3) : ∃ s, G.degree s = 6 ∧ G.Adj (sup i) s ∧ ∃ y, G.degree y = 5 ∧ G.Adj s y := by
    have hm : sup i ∈ T := by rw [he]; exact (E i).property
    obtain ⟨_,s,hs,e⟩ := mem_filter.mp (mem_filter.mp hm).1
    obtain ⟨hs6,y,hy,f⟩ := mem_filter.mp hs
    exact ⟨s,(mem_degreeClass G s 6).1 hs6,e,y,hy,f⟩
  choose s hs e y hy f using ht
  let S : MarkedCubicStar G x := {
    support := sup
    tip := s
    owner := y
    inj := fun a b h => E.injective (Subtype.ext h)
    dx := hx
    es := es
    exhaust := fun v ev => by
      let q : {v : V // v ∈ N} := ⟨v,(G.mem_neighborFinset x v).2 ev⟩
      exact ⟨E.symm q,congrArg Subtype.val (E.apply_symm_apply q)⟩
    ds := fun i => r68_cubic_neighbours_full hc hS hx (es i)
    dt := hs
    dOwner := hy
    et := e
    eo := f }
  exact S.impossible hc

theorem r74_marked_cubic_total (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) :
    (MarkedCubicSupports G).card ≤ 2*(degreeClass G 3).card := by
  classical
  let T := MarkedCubicSupports G
  let C := degreeClass G 3
  have h1 : (T.card:ℤ) ≤ edgesBetween G T C := by
    unfold edgesBetween
    have h (w : V) (hw : w ∈ T) : (1:ℤ) ≤ neighboursIn G C w := by
      obtain ⟨_,hp⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp hw).1).1
      exact hp
    simpa using sum_le_sum (s := T) h
  have h2 : edgesBetween G C T ≤ 2*(C.card:ℤ) := by
    unfold edgesBetween
    have h := sum_le_sum (s := C) (fun x hx => r74_cubic_owner_marked_le_two hc hS ((mem_degreeClass G x 3).1 hx))
    simpa [mul_comm] using h
  have h := edgesBetween_comm G T C
  change T.card ≤ 2*C.card
  omega

theorem r74_four_cubic_marked_edges_upper (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hg : (degreeClass G 3).card = 4) :
    edgesBetween G (MarkedSix G) (degreeClass G 7) ≤ 8 := by
  classical
  let L := privateCubicSupports G
  let P := ActualFiveReceivers G
  let M := MarkedSix G
  let T := MarkedCubicSupports G
  have hp := r73_four_cubic_only_four_receivers hc hS hg
  have hpart := r74_four_receiver_full_partition hc hS hp
  have hd : Disjoint L P := by
    apply disjoint_left.mpr
    intro w hw hwP
    have hh := (mem_filter.mp (mem_sdiff.mp hw).1).2
    rw [r35c_neighboursIn_card] at hh
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((degreeClass G 3).filter (G.Adj w)).card by omega)
    obtain ⟨hx3,e⟩ := mem_filter.mp hx
    obtain ⟨_,_,y,hy,hL'⟩ := mem_filter.mp hwP
    have h3 := (mem_degreeClass G x 3).1 hx3
    have hm := (mem_lowHits G w x).2 ⟨e,by omega⟩
    rw [hL',mem_singleton] at hm
    rw [hm] at h3
    omega
  have hright : edgesBetween G P M = 0 := by
    unfold edgesBetween
    apply sum_eq_zero
    intro w hw
    rw [r35c_neighboursIn_card]
    have hE : M.filter (G.Adj w) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hsM,e⟩ := mem_filter.mp hs
      exact r74_saturated_five_no_six hc hS hg hw
        ((mem_degreeClass G s 6).1 (mem_filter.mp hsM).1) e
    rw [hE,card_empty]
    norm_num
  have hleft : edgesBetween G L M ≤ (T.card:ℤ) := by
    unfold edgesBetween
    have h (w : V) (hw : w ∈ L) :
        neighboursIn G M w ≤ (if w ∈ T then (1:ℤ) else 0) := by
      by_cases ht : w ∈ T
      · rw [if_pos ht]
        have hsub : M.filter (G.Adj w) ⊆ (degreeClass G 6).filter (G.Adj w) :=
          filter_subset_filter _ (filter_subset _ _)
        have h := card_le_card hsub
        have hb := r74_cubic_support_six_capacity hc hw
        rw [r35c_neighboursIn_card] at hb ⊢
        omega
      · rw [if_neg ht,r35c_neighboursIn_card]
        have hE : M.filter (G.Adj w) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro s hs
          obtain ⟨hsM,e⟩ := mem_filter.mp hs
          exact ht (mem_filter.mpr ⟨hw,s,hsM,e⟩)
        rw [hE,card_empty]
        norm_num
    have hs := sum_le_sum (s := L) h
    rw [← sum_filter] at hs
    have hE : L.filter (fun w => w ∈ T) = T := by
      ext w
      simp only [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
    rw [hE] at hs
    simpa using hs
  have hT := r74_marked_cubic_total hc hS
  rw [hg] at hT
  rw [edgesBetween_comm G,hpart]
  change edgesBetween G (L ∪ P) M ≤ 8
  unfold edgesBetween
  rw [sum_union hd]
  change edgesBetween G L M + edgesBetween G P M ≤ 8
  change T.card ≤ 2*4 at hT
  omega

theorem r74_four_receivers_marked_ge_three (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hp : (ActualFiveReceivers G).card = 4) :
    3 ≤ (MarkedSix G).card := by
  classical
  have hF := r72_four_receivers_two_fives hc hS hp
  obtain ⟨y,hyF⟩ := card_pos.mp (show 0 < (FiveVertices G).card by omega)
  have hy := (mem_filter.mp hyF).2
  have hf := (r72_four_receivers_five_profile hc hS hp hy).1
  let N := G.neighborFinset y
  let F := fullNeighbours G y
  have hFN : F ⊆ N := by
    intro w hw
    exact (G.mem_neighborFinset y w).2 ((mem_fullNeighbours G y w).1 hw).1
  have hsub : N \ F ⊆ MarkedSix G := by
    intro s hs
    obtain ⟨hsN,hsF⟩ := mem_sdiff.mp hs
    have e := (G.mem_neighborFinset y s).1 hsN
    have hmin := critical_adj_degree_sum G hc e
    have hmax := hc.max_degree_le s
    have hn7 : G.degree s ≠ 7 := fun h => hsF ((mem_fullNeighbours G y s).2 ⟨e,h⟩)
    have hn4 := r72_four_receivers_no_quartics hc hS hp s
    have hn5 : G.degree s ≠ 5 := by
      intro hs5
      have hval := hc.vizing_adjacency e
      let A := (G.neighborFinset y).filter (fun w => G.degree w = 7 ∧ w ≠ s)
      change 8 ≤ G.degree s + A.card at hval
      have hAF : A ⊆ F := by
        intro w hw
        obtain ⟨hwN,hw7,_⟩ := mem_filter.mp hw
        exact (mem_fullNeighbours G y w).2 ⟨(G.mem_neighborFinset y w).1 hwN,hw7⟩
      have hh := card_le_card hAF
      change F.card = 2 at hf
      omega
    have hs6 : G.degree s = 6 := by omega
    exact mem_filter.mpr ⟨(mem_degreeClass G s 6).2 hs6,y,hy,e.symm⟩
  have hN : N.card = 5 := by simpa [N] using hy
  have h := card_le_card hsub
  change F.card = 2 at hf
  rw [card_sdiff_of_subset hFN,hN,hf] at h
  omega

theorem r74_ordinary_cubic_le_three (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) : (degreeClass G 3).card ≤ 3 := by
  have h4 := r71_ordinary_cubic_le_four hc hS
  by_contra hn
  have hg : (degreeClass G 3).card = 4 := by omega
  have hp := r73_four_cubic_only_four_receivers hc hS hg
  have hmin := r74_four_receivers_marked_ge_three hc hS hp
  have hlow := r74_marked_six_lower (G := G) hc
  have hup := r74_four_cubic_marked_edges_upper hc hS hg
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r74_cubic_owner_marked_le_two
#print axioms Main7A2.AuditSpecial.r74_marked_cubic_total
#print axioms Main7A2.AuditSpecial.r74_four_cubic_marked_edges_upper
#print axioms Main7A2.AuditSpecial.r74_four_receivers_marked_ge_three
#print axioms Main7A2.AuditSpecial.r74_ordinary_cubic_le_three
