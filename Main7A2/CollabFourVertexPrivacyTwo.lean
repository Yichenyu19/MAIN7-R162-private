import Main7A2.R82CQuarticShared
import Main7.SixDensityR5
open Main7 Finset Main7A2.AuditParity
noncomputable section
namespace Main7A2.Collab
open SixDensityLocal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem fullRow_eq_neighboursOfDegree6 (a : V) :
    FullRow G a = SixDensityR5.neighboursOfDegree G 6 a := by
  ext q
  simp [FullRow,SixDensityR5.neighboursOfDegree,and_comm]

theorem neighboursOfDegree_mem (r : Nat) (v w : V) :
    w∈SixDensityR5.neighboursOfDegree G r v ↔ G.Adj v w ∧ G.degree w=r := by
  simp [SixDensityR5.neighboursOfDegree]

/-- The first privacy clause follows directly from the two-full
quartic support lemma. -/
theorem six_density_two_private (hc : SixCritical G) {a q : V}
    (ha : G.degree a=4)
    (hrow : (SixDensityR5.neighboursOfDegree G 6 a).card=2)
    (hq : q∈SixDensityR5.neighboursOfDegree G 6 a) :
    (SixDensityR5.neighboursOfDegree G 4 q).card=1 := by
  have hq' : q∈FullRow G a := by
    rw [fullRow_eq_neighboursOfDegree6]
    exact hq
  have hrow' : (FullRow G a).card=2 := by
    rw [fullRow_eq_neighboursOfDegree6]
    exact hrow
  have hsub : SixDensityR5.neighboursOfDegree G 4 q ⊆ {a} := by
    intro z hz
    obtain ⟨ez,hz4⟩ := (neighboursOfDegree_mem (G:=G) 4 q z).mp hz
    have hzA := quartic_two_full_private hc ha hrow' q hq' z ez (by omega)
    exact mem_singleton.mpr hzA
  have hmem : a∈SixDensityR5.neighboursOfDegree G 4 q := by
    apply (neighboursOfDegree_mem (G:=G) 4 q a).2
    exact ⟨((neighboursOfDegree_mem (G:=G) 6 a q).mp hq).1.symm,ha⟩
  have hle := card_le_card hsub
  have hpos : 0<(SixDensityR5.neighboursOfDegree G 4 q).card :=
    card_pos.mpr ⟨a,hmem⟩
  simp only [card_singleton] at hle
  omega

end Main7A2.Collab
#print axioms Main7A2.Collab.six_density_two_private
