import Main7A2.R45CNoFiveCleanJoint
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r69_eight_cubic_five_profile (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hg : (degreeClass G 3).card = 8)
    {y : V} (hy : G.degree y = 5) :
    (fullNeighbours G y).card = 2 ∧ PNeighbours G y = fullNeighbours G y := by
  classical
  obtain ⟨_,_,hE⟩ := r68_eight_cubic_terminal hc hS hg
  have hf : (fullNeighbours G y).card = 2 := by
    by_contra hn
    have hm : y ∈ OrdinaryFiveExtra G :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hy⟩,hn⟩
    rw [hE] at hm
    simp at hm
  have h4 : ∀ v, G.Adj y v → G.degree v ≠ 4 := by
    intro v e hv
    exact r44c_no_tight45 G hc hS hv hy e.symm
  refine ⟨hf,Subset.antisymm ?_ ?_⟩
  · intro w hw
    obtain ⟨hp,e⟩ := mem_filter.mp hw
    exact (mem_fullNeighbours G y w).2 ⟨e,(mem_filter.mp hp).2.1⟩
  · intro w hw
    have hL := five_two_full_all_private hc hy hf h4 w hw
    have hP := (five_receiver_iff_one_on_edge hc hy hw).2 (by simp [hL])
    exact mem_filter.mpr ⟨hP,((mem_fullNeighbours G y w).1 hw).1⟩

theorem r69_eight_cubic_two_fives (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hg : (degreeClass G 3).card = 8) :
    (FiveVertices G).card = 2 := by
  classical
  obtain ⟨_,hp,_⟩ := r68_eight_cubic_terminal hc hS hg
  have hs := five_owner_incidence_sum (G := G) (ActualFiveReceivers G)
    (fun w hw => private_five_unique_owner hw)
  change (∑ y ∈ FiveVertices G, ((PNeighbours G y).card:ℚ)) =
    ((ActualFiveReceivers G).card:ℚ) at hs
  have h (y : V) (hy : y ∈ FiveVertices G) : ((PNeighbours G y).card:ℚ) = 2 := by
    obtain ⟨h1,h2⟩ := r69_eight_cubic_five_profile hc hS hg (mem_filter.mp hy).2
    rw [h2,h1]
    norm_num
  rw [sum_congr rfl h,hp] at hs
  simp only [sum_const,nsmul_eq_mul] at hs
  have hq : ((FiveVertices G).card:ℚ) = 2 := by norm_num at hs; linarith
  exact_mod_cast hq

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r69_eight_cubic_five_profile
#print axioms Main7A2.AuditSpecial.r69_eight_cubic_two_fives
