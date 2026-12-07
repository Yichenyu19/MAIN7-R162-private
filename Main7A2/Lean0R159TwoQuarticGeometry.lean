import Main7A2.Lean0R159TwoPrivateReceiver
import Main7A2.CollabSharedQuarticEquality

open Main7 Finset Main7A2 Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget Main7A2.Lean0R147
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Lean0R159
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Isolate the sharp local triangle obstruction in the last
singleton positive-six profile, conditional only on zero cubics. -/
theorem two_quartic_triangle_obstruction (hc : SevenCritical G) (hS : defectSum G≤2)
    (x : V) (dx : G.degree x=5) (hfive : ∀ v,G.degree v=5→v=x)
    (hk : (degreeClass G 4).card=2) (hg : (degreeClass G 3).card=0)
    (hN : (PrivateQuarticSupports G).card=1) (hb : (MixedOwned G).card=3) :
    ∃ a b t : V, a≠b ∧ G.degree a=4 ∧ G.degree b=4 ∧
      t∈fullNeighbours G a ∩ fullNeighbours G b ∧ (lowHits G t).card=2 ∧
      ((fullNeighbours G t∩fullNeighbours G a).card≥2 ∨
       (fullNeighbours G t∩fullNeighbours G b).card≥2) := by
  classical
  let A := degreeClass G 4
  have hAc : A.card=2 := hk
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
  obtain ⟨b,hbA,hbn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a}:Finset V).card<A.card by simp [A,hk])
  have hab : a≠b := fun h => hbn (by simp [h])
  have da := (mem_degreeClass G a 4).1 ha
  have db := (mem_degreeClass G b 4).1 hbA
  have hA : A={a,b} := by
    symm
    apply eq_of_subset_of_card_le
    · intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl <;> assumption
    · rw [card_pair hab]
      exact le_of_eq hAc
  have ht := r97_quartic_incidence hc hS
  rw [hk,hN,hb] at ht
  have hD : (DoubleFull G).card=2 := by omega
  have he : DoubleFull G=fullNeighbours G a ∩ fullNeighbours G b := by
    ext q
    constructor
    · intro hq
      have hd := r97_double_support_two_quartics hc hS hq
      have dq := (mem_degreeClass G q 7).1 (mem_filter.mp hq).1
      rw [r35c_neighboursIn_card] at hd
      change ((A.filter (G.Adj q)).card:ℤ)=2 at hd
      have hset : A.filter (G.Adj q)=A := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have ea : G.Adj q a := by
        have h := ha
        change a∈A at h
        rw [← hset] at h
        exact (mem_filter.mp h).2
      have eb : G.Adj q b := by
        have h := hbA
        change b∈A at h
        rw [← hset] at h
        exact (mem_filter.mp h).2
      exact mem_inter.mpr ⟨(mem_fullNeighbours G a q).2 ⟨ea.symm,dq⟩,
        (mem_fullNeighbours G b q).2 ⟨eb.symm,dq⟩⟩
    · intro hq
      obtain ⟨haq,hbq⟩ := mem_inter.mp hq
      obtain ⟨ea,dq⟩ := (mem_fullNeighbours G a q).1 haq
      have eb := ((mem_fullNeighbours G b q).1 hbq).1
      have hsub : ({a,b}:Finset V)⊆(Low G).filter (G.Adj q) := by
        intro v hv
        simp only [mem_insert,mem_singleton] at hv
        rcases hv with rfl|rfl
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,ea.symm⟩
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,eb.symm⟩
      have h := card_le_card hsub
      rw [card_pair hab] at h
      exact mem_filter.mpr ⟨(mem_degreeClass G q 7).2 dq,by rw [r35c_neighboursIn_card]; omega⟩
  have hp : (fullNeighbours G a∩fullNeighbours G b).card=2 := by rw [← he,hD]
  obtain ⟨t,htD⟩ := card_pos.mp (show 0<(DoubleFull G).card by omega)
  have htI : t∈fullNeighbours G a∩fullNeighbours G b := he ▸ htD
  have hl := (r97_double_exact hc hS htD).1
  have hQ := r51c_full_degree_count G hc hS
  rw [hg,hk,singleton_five_set dx hfive,card_singleton] at hQ
  have hQ7 : (degreeClass G 7).card=7 := by omega
  have h6 := (collab_shared_quartic_six_cap hc da (mem_inter.mp htI).1 hl).2
  have h := collab_quartic_union_capacity hc hS da db htI hl
  dsimp only at h
  rw [hQ7,hp] at h
  exact ⟨a,b,t,hab,da,db,htI,hl,by omega⟩

end Main7A2.Lean0R159
#print axioms Main7A2.Lean0R159.two_quartic_triangle_obstruction
