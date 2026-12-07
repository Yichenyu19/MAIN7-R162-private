import Main7A2.R81CTwoTwoResidual
import Main7A2.AuditR100OrdinaryFourStrong
open Main7 Finset Main7A2.AuditSpecial Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def FullRow (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  (G.neighborFinset v).filter (fun q => G.degree q=6)

/-- Every full support of a quartic with exactly two full neighbours
is private among all vertices of degree at most four. -/
theorem quartic_two_full_private (hc : SixCritical G) {a : V}
    (ha : G.degree a=4) (hf : (FullRow G a).card=2) :
    ∀ q ∈ FullRow G a, ∀ z, G.Adj q z → G.degree z≤4 → z=a := by
  classical
  have hN : (G.neighborFinset a).card=4 := by rw [SimpleGraph.card_neighborFinset_eq_degree,ha]
  obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card
    (show (FullRow G a).card < (G.neighborFinset a).card by omega)
  have e := (G.mem_neighborFinset a b).1 hb
  have hb6 : G.degree b≠6 := fun h => hbn (mem_filter.mpr ⟨hb,h⟩)
  have hsum := (edge_minimal hc).adj_degree_sum_ge e
  have hval := (edge_minimal hc).vizing_adjacency hc.degree_le_six e
  have hs : (G.neighborFinset a).filter (fun w => G.degree w=6 ∧ w≠b) ⊆ FullRow G a :=
    fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2.1⟩
  have hh := card_le_card hs
  have hb5 : G.degree b=5 := by have h := hc.degree_le_six b; omega
  have hgood := r99_nearGoodSix_any G (edge_minimal hc) hc.degree_le_six e.symm
    (by omega : G.degree b≤5) (by omega : G.degree a≤5) (by omega)
  have hsub : GoodSixSlots G a b ⊆ FullRow G a := by
    intro q hq
    obtain ⟨hqN,_,hq6,_⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hqN,hq6⟩
  have he : GoodSixSlots G a b=FullRow G a := eq_of_subset_of_card_le hsub (by omega)
  intro q hq z eqz hz
  by_contra hn
  have hzb : z≠b := by intro h; rw [h,hb5] at hz; omega
  have h := (mem_filter.mp (he.symm ▸ hq)).2.2.2 z hn hzb eqz
  omega

theorem two_two_quartic_unique (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {a : V} (ha : G.degree a=4) :
    ∀ z, 3≤G.degree z → G.degree z≤4 → z=a := by
  obtain ⟨_,_,hF,haF⟩ := two_two_other_low_profile hc h2 hQ (v:=a) (by omega) (by omega)
  have hrow : (FullRow G a).card=2 := by unfold FullRow; rw [haF,hF]
  intro z hz hz'
  obtain ⟨_,_,_,hzF⟩ := two_two_other_low_profile hc h2 hQ hz hz'
  obtain ⟨q,hq⟩ := card_pos.mp (show 0<(FreeFull G).card by omega)
  have hqa : q ∈ FullRow G a := by unfold FullRow; rw [haF]; exact hq
  exact quartic_two_full_private hc ha hrow q hqa z
    ((G.mem_neighborFinset z q).1 (mem_filter.mp (hzF.symm ▸ hq)).1).symm hz'

theorem two_two_quartic_profile (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    (h4 : 0<(degreeClass G 4).card) :
    (degreeClass G 3).card=0 ∧ (degreeClass G 4).card=1 ∧ (degreeClass G 6).card=10 := by
  obtain ⟨a,ha⟩ := card_pos.mp h4
  have ha4 := (mem_degreeClass G a 4).1 ha
  have hu := two_two_quartic_unique hc h2 hQ ha4
  have h4le : (degreeClass G 4).card≤1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have hx4 := (mem_degreeClass G x 4).1 hx
    have hy4 := (mem_degreeClass G y 4).1 hy
    exact (hu x (by omega) (by omega)).trans (hu y (by omega) (by omega)).symm
  have h3 : (degreeClass G 3).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hz3 := (mem_degreeClass G z 3).1 hz
    rw [hu z (by omega) (by omega),ha4] at hz3
    omega
  exact ⟨h3,by omega,(two_two_other_low_profile hc h2 hQ (v:=a) (by omega) (by omega)).1⟩

/-- The quartic case has excess >=3, leaving two sharply specified
degree profiles for any bad density candidate with two two-owners. -/
theorem two_two_bad_profiles (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V := V)≤2) :
    (degreeClass G 4).card=0 ∧
      (((degreeClass G 3).card=0 ∧ (degreeClass G 6).card=8) ∨
       ((degreeClass G 3).card=1 ∧ (degreeClass G 6).card=10)) := by
  have he := excess_layers hc
  have h4 : (degreeClass G 4).card=0 := by
    by_contra hn
    obtain ⟨h3,h4,hq⟩ := two_two_quartic_profile hc h2 hQ (by omega)
    omega
  refine ⟨h4,?_⟩
  by_cases h3 : (degreeClass G 3).card=0
  · have hq := two_full_population_refined hc (by omega : 0<(degreeClass G 2).card)
    exact Or.inl ⟨h3,by omega⟩
  · obtain ⟨h3',_,hq⟩ := two_two_cubic_profile hc h2 hQ (by omega)
    exact Or.inr ⟨h3',hq⟩

end Main7A2.SixDensityLocal
#print axioms Main7A2.SixDensityLocal.quartic_two_full_private
#print axioms Main7A2.SixDensityLocal.two_two_quartic_unique
#print axioms Main7A2.SixDensityLocal.two_two_quartic_profile
#print axioms Main7A2.SixDensityLocal.two_two_bad_profiles
