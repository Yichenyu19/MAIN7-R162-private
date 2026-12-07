import Main7A2.AuditR75R66OneLockedStem
import Main7A2.AuditR75R66FixedComplement
import Main7A2.AuditR74FourCubicClosed
open Finset Main7 Main7A2.AuditParity Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- W_r of R66, with actual nonfull neighbour witnesses. -/
def RigidSix (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (degreeClass G 6).filter (fun s => ∃ t, G.degree t < 7 ∧ G.Adj s t)

def RigidCubicSupports (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (privateCubicSupports G).filter (fun w => ∃ s ∈ RigidSix G, G.Adj w s)

/-- R66 O.1 for all six vertices having a nonfull neighbour. -/
theorem r75_cubic_owner_rigid_le_one (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) {x : V} (hx : G.degree x = 3) :
    neighboursIn G (RigidCubicSupports G) x ≤ 1 := by
  classical
  rw [r35c_neighboursIn_card]
  let T := (RigidCubicSupports G).filter (G.Adj x)
  change (T.card:ℤ) ≤ 1
  by_contra hn
  obtain ⟨y,hy,z,hz,hyz⟩ := one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨hyT,ey⟩ := mem_filter.mp hy
  obtain ⟨hzT,ez⟩ := mem_filter.mp hz
  obtain ⟨_,s,hs,es⟩ := mem_filter.mp hyT
  obtain ⟨_,t,ht,et⟩ := mem_filter.mp hzT
  obtain ⟨hs6,u,hu,esu⟩ := mem_filter.mp hs
  obtain ⟨ht6,v,hv,etv⟩ := mem_filter.mp ht
  have hs' := (mem_degreeClass G s 6).1 hs6
  have ht' := (mem_degreeClass G t 6).1 ht6
  have hfull (w : V) (e : G.Adj x w) : G.degree w = 7 :=
    r68_cubic_neighbours_full hc hS hx e
  have hsx : s ≠ x := by intro h; rw [h] at hs'; omega
  have htx : t ≠ x := by intro h; rw [h] at ht'; omega
  have hux : u ≠ x := by
    intro h; subst u
    have h := hfull s esu.symm
    omega
  have hvx : v ≠ x := by
    intro h; subst v
    have h := hfull t etv.symm
    omega
  have huy : u ≠ y := by intro h; rw [h,hfull y ey] at hu; omega
  have hvz : v ≠ z := by intro h; rw [h,hfull z ez] at hv; omega
  apply r75_two_locked_supports_impossible hc hx hyz ey ez hfull
    (by omega : G.degree s < 7) (by omega : G.degree t < 7) hsx htx es et
  · intro φ b hxb hyb
    exact r75_six_stem_rigid hc ey hx (hfull y ey) hs' hu hux huy φ b hxb hyb
      (cubicStarCore_le_root x y ⟨es,ey.ne.symm,hsx⟩)
      (cubicStarCore_le_root x y ⟨esu,hsx,hux⟩)
  · intro φ b hxb hzb
    exact r75_six_stem_rigid hc ez hx (hfull z ez) ht' hv hvx hvz φ b hxb hzb
      (cubicStarCore_le_root x z ⟨et,ez.ne.symm,htx⟩)
      (cubicStarCore_le_root x z ⟨etv,htx,hvx⟩)

theorem r75_rigid_cubic_total (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) :
    (RigidCubicSupports G).card ≤ (degreeClass G 3).card := by
  classical
  let T := RigidCubicSupports G
  let C := degreeClass G 3
  have h1 : (T.card:ℤ) ≤ edgesBetween G T C := by
    unfold edgesBetween
    have h (w : V) (hw : w ∈ T) : (1:ℤ) ≤ neighboursIn G C w := by
      obtain ⟨_,hp⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp hw).1).1
      exact hp
    simpa using sum_le_sum (s := T) h
  have h2 : edgesBetween G C T ≤ (C.card:ℤ) := by
    unfold edgesBetween
    simpa using sum_le_sum (s := C) (fun x hx => r75_cubic_owner_rigid_le_one hc hS ((mem_degreeClass G x 3).1 hx))
  have h := edgesBetween_comm G T C
  change T.card ≤ C.card
  omega
/-- The actual edge bound used by R66 equation (*) and the
marked-slack lemma. Counting only distinct supports would be weaker
without the physical VAL bound of one six-neighbour per support. -/
theorem r75_rigid_cubic_edges_le (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    edgesBetween G (privateCubicSupports G) (RigidSix G) ≤ ((degreeClass G 3).card:ℤ) := by
  classical
  let L := privateCubicSupports G
  let M := RigidSix G
  let T := RigidCubicSupports G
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
  have hT := r75_rigid_cubic_total hc hS
  change T.card ≤ (degreeClass G 3).card at hT
  exact hleft.trans (by exact_mod_cast hT)

theorem r75_marked_cubic_edges_le (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    edgesBetween G (privateCubicSupports G) (MarkedSix G) ≤ ((degreeClass G 3).card:ℤ) := by
  classical
  have hsub : MarkedSix G ⊆ RigidSix G := by
    intro s hs
    obtain ⟨hs6,y,hy,e⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hs6,y,by omega,e⟩
  have h : edgesBetween G (privateCubicSupports G) (MarkedSix G) ≤
      edgesBetween G (privateCubicSupports G) (RigidSix G) := by
    rw [edgesBetween_comm G (privateCubicSupports G) (MarkedSix G),
      edgesBetween_comm G (privateCubicSupports G) (RigidSix G)]
    unfold edgesBetween
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro s _ _
    rw [r35c_neighboursIn_card]
    positivity
  exact h.trans (r75_rigid_cubic_edges_le hc hS)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r75_cubic_owner_rigid_le_one
#print axioms Main7A2.AuditSpecial.r75_rigid_cubic_total
#print axioms Main7A2.AuditSpecial.r75_rigid_cubic_edges_le
#print axioms Main7A2.AuditSpecial.r75_marked_cubic_edges_le
