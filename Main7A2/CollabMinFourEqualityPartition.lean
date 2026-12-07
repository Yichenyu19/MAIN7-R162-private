import Main7A2.CollabMinFourEqualityCore
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem min_four_equality_partition (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v)
    (heq : ((degreeVertices G 4).card:ℤ)=2*inducedExcess G 5 univ)
    (h4 : (degreeClass G 4).card=4) (h6 : (degreeClass G 6).card=6) :
    ∃ a b c d : V, G.degree a=4 ∧ G.degree b=4 ∧ G.degree c=4 ∧ G.degree d=4 ∧
      G.Adj a b ∧ G.Adj c d ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧
      degreeClass G 4={a,b,c,d} ∧
      (FullRow G a).card=3 ∧ (FullRow G c).card=3 ∧
      FullRow G a=FullRow G b ∧ FullRow G c=FullRow G d ∧
      Disjoint (FullRow G a) (FullRow G c) ∧
      FullRow G a ∪ FullRow G c=degreeClass G 6 := by
  let A := degreeClass G 4
  obtain ⟨a,haA⟩ := card_pos.mp (show 0<A.card by change 0<(degreeClass G 4).card; omega)
  have ha := (mem_degreeClass G a 4).1 haA
  obtain ⟨b,eab,hb,hab⟩ := min_four_equality_quartic_partner hc hmin heq ha
  have hbA : b∈A := (mem_degreeClass G b 4).2 hb
  have hbrem : b∈A.erase a := mem_erase.mpr ⟨eab.ne.symm,hbA⟩
  have hrem : ((A.erase a).erase b).card=2 := by
    rw [card_erase_of_mem hbrem,card_erase_of_mem haA]
    change (degreeClass G 4).card-1-1=2
    omega
  obtain ⟨c,d,hcd,hrem'⟩ := card_eq_two.mp hrem
  have hcR : c∈(A.erase a).erase b := by rw [hrem']; simp
  have hdR : d∈(A.erase a).erase b := by rw [hrem']; simp
  have hcb := (mem_erase.mp hcR).1
  have hca := (mem_erase.mp (mem_erase.mp hcR).2).1
  have hdb := (mem_erase.mp hdR).1
  have hda := (mem_erase.mp (mem_erase.mp hdR).2).1
  have hcA := (mem_erase.mp (mem_erase.mp hcR).2).2
  have hdA := (mem_erase.mp (mem_erase.mp hdR).2).2
  have hc4 := (mem_degreeClass G c 4).1 hcA
  have hd4 := (mem_degreeClass G d 4).1 hdA
  have hcover : A={a,b,c,d} := by
    ext v
    constructor
    · intro hv
      by_cases h1 : v=a
      · simp [h1]
      by_cases h2 : v=b
      · simp [h2]
      have hv' : v∈(A.erase a).erase b := mem_erase.mpr ⟨h2,mem_erase.mpr ⟨h1,hv⟩⟩
      rw [hrem'] at hv'
      simp only [mem_insert,mem_singleton] at hv' ⊢
      tauto
    · simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl|rfl|rfl)
      · exact haA
      · exact hbA
      · exact hcA
      · exact hdA
  obtain ⟨z,ecz,hz4,_⟩ := min_four_equality_quartic_partner hc hmin heq hc4
  have hzA : z∈A := (mem_degreeClass G z 4).2 hz4
  have hz : z=d := by
    rw [hcover] at hzA
    simp only [mem_insert,mem_singleton] at hzA
    rcases hzA with h|h|h|h
    · subst z
      exact (hcb (hab c ecz.symm (by omega))).elim
    · subst z
      obtain ⟨w,ebw,hw4,hbw⟩ := min_four_equality_quartic_partner hc hmin heq hb
      have hw : a=w := hbw a eab.symm (by omega)
      have hw' : c=w := hbw c ecz.symm (by omega)
      exact (hca (hw'.trans hw.symm)).elim
    · exact (ecz.ne h.symm).elim
    · exact h
  rw [hz] at ecz
  have habrow := min_four_equality_same_support hc hmin heq ha hb eab
  have hcdrow := min_four_equality_same_support hc hmin heq hc4 hd4 ecz
  have hpa := SixDensityR5.full_neighbour_pattern_at_equality G
    (edge_minimal hc) hc.degree_le_six hmin (six_density_four_privacy hc) heq ha
  have hpc := SixDensityR5.full_neighbour_pattern_at_equality G
    (edge_minimal hc) hc.degree_le_six hmin (six_density_four_privacy hc) heq hc4
  rw [← fullRow_eq_neighboursOfDegree6] at hpa hpc
  have hdis : Disjoint (FullRow G a) (FullRow G c) := by
    apply disjoint_left.mpr
    intro q hqa hqc
    obtain ⟨hqaN,hq6⟩ := mem_filter.mp hqa
    have eaq := (G.mem_neighborFinset a q).1 hqaN
    have ecq := (G.mem_neighborFinset c q).1 (mem_filter.mp hqc).1
    have hh := four_pair_support_private hc ha hb eab.symm hq6 eaq ecq.symm (by omega)
    exact hh.elim hca hcb
  have hu : FullRow G a ∪ FullRow G c⊆degreeClass G 6 := by
    intro q hq
    rcases mem_union.mp hq with h|h
    · exact (mem_degreeClass G q 6).2 (mem_filter.mp h).2
    · exact (mem_degreeClass G q 6).2 (mem_filter.mp h).2
  have hfull : FullRow G a ∪ FullRow G c=degreeClass G 6 := by
    apply eq_of_subset_of_card_le hu
    rw [card_union_of_disjoint hdis,hpa.1,hpc.1,h6]
  exact ⟨a,b,c,d,ha,hb,hc4,hd4,eab,ecz,hca.symm,hda.symm,hcb.symm,hdb.symm,
    hcover,hpa.1,hpc.1,habrow,hcdrow,hdis,hfull⟩

end Main7A2.Collab
#print axioms Main7A2.Collab.min_four_equality_partition
