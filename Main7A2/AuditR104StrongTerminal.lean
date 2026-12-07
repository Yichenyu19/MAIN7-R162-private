import Main7A2.AuditR104StrongEquality
open Main7 Finset Main7.ProperEdgeColouring Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ResidualArms
open MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y h q w v z u : V} (P : ResidualArms G x y h q w v z u)
include P

theorem common_quartic_rows (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    fullNeighbours G z ∩ fullNeighbours G u = DoubleFull G := by
  classical
  obtain ⟨hz,hu,hzu⟩ := P.quartic_ends hc
  obtain ⟨_,_,hK,_⟩ := P.equality_profile hc hS
  ext b
  constructor
  · intro hb
    obtain ⟨hbz,hbu⟩ := mem_inter.mp hb
    obtain ⟨ez,db⟩ := (mem_fullNeighbours G z b).1 hbz
    have eu := ((mem_fullNeighbours G u b).1 hbu).1
    have hsub : ({z,u}:Finset V) ⊆ (Low G).filter (G.Adj b) := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with he | he
      · subst a; exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,ez.symm⟩
      · subst a; exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,eu.symm⟩
    have h := card_le_card hsub
    rw [card_pair hzu] at h
    exact mem_filter.mpr ⟨(mem_degreeClass G b 7).2 db,by rw [r35c_neighboursIn_card]; omega⟩
  · intro hb
    have h := r97_double_support_two_quartics hc hS hb
    have db := (mem_degreeClass G b 7).1 (mem_filter.mp hb).1
    have hc' : ((degreeClass G 4).filter (G.Adj b)).card = 2 := by
      rw [r35c_neighboursIn_card] at h
      omega
    have he : (degreeClass G 4).filter (G.Adj b) = {z,u} := by
      apply eq_of_subset_of_card_le
      · rw [← hK]
        exact filter_subset _ _
      · rw [hc',card_pair hzu]
    have ez := (mem_filter.mp (show z ∈ (degreeClass G 4).filter (G.Adj b) by rw [he]; simp)).2
    have eu := (mem_filter.mp (show u ∈ (degreeClass G 4).filter (G.Adj b) by rw [he]; simp)).2
    exact mem_inter.mpr ⟨(mem_fullNeighbours G z b).2 ⟨ez.symm,db⟩,
      (mem_fullNeighbours G u b).2 ⟨eu.symm,db⟩⟩

theorem quartic_union_six (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    (fullNeighbours G z ∪ fullNeighbours G u).card = 6 := by
  obtain ⟨hz,hu,_⟩ := P.quartic_ends hc
  obtain ⟨_,_,_,hD⟩ := P.equality_profile hc hS
  have he := card_union_add_card_inter (fullNeighbours G z) (fullNeighbours G u)
  rw [P.common_quartic_rows hc hS,hD,r94_quartic_full_card hc hS hz,
    r94_quartic_full_card hc hS hu] at he
  omega

/-- Exact terminal of ordinary-no-double-strong.  The only
unresolved interface is the stronger Sanders--Zhao/CLMZ 2.6
local triangle bound, supplied explicitly, not as an axiom. -/
theorem terminal_of_triangle_bound (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (htriangle : ∀ b ∈ DoubleFull G,
      neighboursIn G (fullNeighbours G z) b ≤ 1 ∧
      neighboursIn G (fullNeighbours G u) b ≤ 1) : False := by
  classical
  obtain ⟨hz,hu,hzu⟩ := P.quartic_ends hc
  obtain ⟨_,_,_,hD⟩ := P.equality_profile hc hS
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (DoubleFull G).card by omega)
  have hI : b ∈ fullNeighbours G z ∩ fullNeighbours G u := by
    rw [P.common_quartic_rows hc hS]
    exact hb
  have e := ((mem_fullNeighbours G z b).1 (mem_inter.mp hI).1).1
  have hlow := full_count_val G hc e.symm
  rw [hz] at hlow
  let A := fullNeighbours G z ∪ fullNeighbours G u
  let F := degreeClass G 7
  have hsub : A ⊆ F := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · exact (mem_degreeClass G a 7).2 ((mem_fullNeighbours G z a).1 ha).2
    · exact (mem_degreeClass G a 7).2 ((mem_fullNeighbours G u a).1 ha).2
  have hF : F.card ≤ 7 := P.full_count_seven hc hS
  have hA : A.card = 6 := P.quartic_union_six hc hS
  have hOut : (F \ A).card ≤ 1 := by
    rw [card_sdiff_of_subset hsub,hA]
    omega
  have hcover : F ⊆ A ∪ (F \ A) := by
    intro a ha
    by_cases hm : a ∈ A
    · exact mem_union_left _ hm
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ha,hm⟩)
  have h1 := nb_bound (G := G) F (A ∪ (F \ A)) b (filter_subset_filter _ hcover)
  have h2 := nb_union (G := G) A (F \ A) b
  have h3 := nb_union (G := G) (fullNeighbours G z) (fullNeighbours G u) b
  have h4 := nb_card (G := G) (F \ A) b
  obtain ⟨h5,h6⟩ := htriangle b hb
  change 8 ≤ (4:ℤ) + neighboursIn G F b at hlow
  change neighboursIn G A b ≤ neighboursIn G (fullNeighbours G z) b + neighboursIn G (fullNeighbours G u) b at h3
  omega

end Main7A2.AuditSpecial.ResidualArms
#print axioms Main7A2.AuditSpecial.ResidualArms.common_quartic_rows
#print axioms Main7A2.AuditSpecial.ResidualArms.quartic_union_six
#print axioms Main7A2.AuditSpecial.ResidualArms.terminal_of_triangle_bound
