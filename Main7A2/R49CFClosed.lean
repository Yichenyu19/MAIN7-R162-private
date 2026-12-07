import Main7A2.R49CFGeometryFinish
open Finset Main7 Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- The entire F-only no-five domain is impossible. No external
Sanders--Zhao contract is needed for this terminal. -/
theorem r49c_F_closed (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅)
    (hall : ∀ v, G.degree v = 4 → (fullNeighbours G v).card = 4) : False := by
  classical
  obtain ⟨p,q,hpq,hQ⟩ := card_eq_two.mp (r48c_F_two_quartics G hc hS hF hall)
  have hp4 : G.degree p = 4 := (mem_degreeClass G p 4).1 (by rw [hQ]; simp)
  have hq4 : G.degree q = 4 := (mem_degreeClass G q 4).1 (by rw [hQ]; simp)
  obtain ⟨_,_,hZ,hg⟩ := r48c_F_terminal G hc hS hF hall
  let P := fullNeighbours G p
  let Q := fullNeighbours G q
  let U := P ∪ Q
  have hP : P.card = 4 := hall p hp4
  have hQc : Q.card = 4 := hall q hq4
  have hI : (P ∩ Q).card = 2 := r48c_F_two_shared_exact G hc hS hF hall hpq hQ
  obtain ⟨x,a,hxa,he⟩ := card_eq_two.mp hI
  have hxI : x ∈ P ∩ Q := by rw [he]; simp
  have haI : a ∈ P ∩ Q := by rw [he]; simp
  obtain ⟨hxp,hxq⟩ := mem_inter.mp hxI
  obtain ⟨hap,haq⟩ := mem_inter.mp haI
  obtain ⟨epx,hx7⟩ := (mem_fullNeighbours G p x).1 hxp
  obtain ⟨epa,ha7⟩ := (mem_fullNeighbours G p a).1 hap
  have eqx := ((mem_fullNeighbours G q x).1 hxq).1
  have eqa := ((mem_fullNeighbours G q a).1 haq).1
  have hna := r49c_F_shared_independent G hc hS hF hall hpq hQ hxI haI hxa
  have hU : U.card = 6 := by
    have h := card_union_add_card_inter P Q
    change U.card + (P ∩ Q).card = P.card + Q.card at h
    omega
  have hsub : ({x,a}:Finset V) ⊆ U := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_union_left _ hxp
    · exact mem_union_left _ hap
  let W := U \ {x,a}
  have hW : W.card = 4 := by
    dsimp [W]
    rw [card_sdiff_of_subset hsub,card_pair hxa,hU]
  have hpool {s t : V} (hs : s ∈ P) (hst : ¬ G.Adj s t)
      (heq : ({s,t}:Finset V) = {x,a}) : fullNeighbours G s = W := by
    obtain ⟨eps,hs7⟩ := (mem_fullNeighbours G p s).1 hs
    have hsW : fullNeighbours G s ⊆ W := by
      intro v hv
      obtain ⟨esv,hv7⟩ := (mem_fullNeighbours G s v).1 hv
      obtain ⟨b,hb,hbv⟩ := r48c_F_full_cover G hc hS hF hZ hg hv7
      rw [hQ,mem_insert,mem_singleton] at hb
      have hvU : v ∈ U := by
        rcases hb with hb | hb
        · rw [hb] at hbv
          exact mem_union_left _ hbv
        · rw [hb] at hbv
          exact mem_union_right _ hbv
      refine mem_sdiff.mpr ⟨hvU,?_⟩
      rw [← heq,mem_insert,mem_singleton]
      rintro (rfl | rfl)
      · exact esv.ne rfl
      · exact hst esv
    apply eq_of_subset_of_card_le hsW
    have hval := hc.vizing_adjacency eps.symm
    let T := (G.neighborFinset s).filter (fun v => G.degree v = 7 ∧ v ≠ p)
    change 8 ≤ G.degree p + T.card at hval
    have hT : T ⊆ fullNeighbours G s := by
      intro v hv
      obtain ⟨hvN,hv7,_⟩ := mem_filter.mp hv
      exact (mem_fullNeighbours G s v).2 ⟨(G.mem_neighborFinset s v).1 hvN,hv7⟩
    have hcard := card_le_card hT
    omega
  have hxW := hpool hxp hna rfl
  have haW := hpool hap (fun h => hna h.symm) (by rw [Finset.pair_comm])
  have hQN : Q = G.neighborFinset q := by
    apply eq_of_subset_of_card_le
    · intro v hv
      exact (G.mem_neighborFinset q v).2 ((mem_fullNeighbours G q v).1 hv).1
    · rw [SimpleGraph.card_neighborFinset_eq_degree,hq4,hQc]
  have hPN : P = G.neighborFinset p := by
    apply eq_of_subset_of_card_le
    · intro v hv
      exact (G.mem_neighborFinset p v).2 ((mem_fullNeighbours G p v).1 hv).1
    · rw [SimpleGraph.card_neighborFinset_eq_degree,hp4,hP]
  let B := Q \ {x,a}
  have hB : B.card = 2 := by
    have hsubQ : ({x,a}:Finset V) ⊆ Q := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    dsimp [B]
    rw [card_sdiff_of_subset hsubQ,card_pair hxa,hQc]
  obtain ⟨u,v,huv,hBV⟩ := card_eq_two.mp hB
  have huB : u ∈ B := by rw [hBV]; simp
  have hvB : v ∈ B := by rw [hBV]; simp
  obtain ⟨huQ,huN⟩ := mem_sdiff.mp huB
  obtain ⟨hvQ,hvN⟩ := mem_sdiff.mp hvB
  have huW : u ∈ W := mem_sdiff.mpr ⟨mem_union_right _ huQ,huN⟩
  have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_union_right _ hvQ,hvN⟩
  have exu := ((mem_fullNeighbours G x u).1 (hxW.symm ▸ huW)).1
  have exv := ((mem_fullNeighbours G x v).1 (hxW.symm ▸ hvW)).1
  obtain ⟨equ,hu7⟩ := (mem_fullNeighbours G q u).1 huQ
  obtain ⟨eqv,hv7⟩ := (mem_fullNeighbours G q v).1 hvQ
  have hpu : p ≠ u := by intro h; rw [← h,hp4] at hu7; omega
  have hpv : p ≠ v := by intro h; rw [← h,hp4] at hv7; omega
  have hau : a ≠ u := fun h => huN (by simp [h])
  have hav : a ≠ v := fun h => hvN (by simp [h])
  apply r49c_F_geometry_impossible hc epx.symm hx7 hp4 hq4 ha7 hpq hxa huv hpu hpv
    hau hav eqx.symm epa eqa.symm exu equ.symm exv eqv.symm
  intro r epr hrx hra
  have hrP : r ∈ P := by rw [hPN]; exact (G.mem_neighborFinset p r).2 epr
  have hr7 := ((mem_fullNeighbours G p r).1 hrP).2
  have hrN : r ∉ ({x,a}:Finset V) := by simp [hrx,hra]
  have hrW : r ∈ W := mem_sdiff.mpr ⟨mem_union_left _ hrP,hrN⟩
  have exr := ((mem_fullNeighbours G x r).1 (hxW.symm ▸ hrW)).1
  have ear := ((mem_fullNeighbours G a r).1 (haW.symm ▸ hrW)).1
  refine ⟨hr7,exr,ear.symm,?_⟩
  intro eqr
  have hrQ : r ∈ Q := by rw [hQN]; exact (G.mem_neighborFinset q r).2 eqr
  have hh : r ∈ P ∩ Q := mem_inter.mpr ⟨hrP,hrQ⟩
  rw [he] at hh
  exact hrN hh

end Main7A2
#print axioms Main7A2.r49c_F_closed
