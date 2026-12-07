import Main7A2.R51CPaperInterface
import Main7.DeliveryTutteSeven
import Main7.DeliveryTutteCuts
import Main7A2.AuditR77R66FourReceiversBound

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {ι : Type*} [Fintype ι] {Z : Finset V}

namespace SmallEvenTutte
variable (P : Main7.TuttePartition G Z ι)

theorem block_outside {i : ι} {v : V} (hv : v ∈ P.blocks i) : v ∉ Z := by
  classical
  letI : DecidableEq V := Classical.decEq V
  have hm : v ∈ (univ : Finset ι).biUnion P.blocks :=
    mem_biUnion.mpr ⟨i,mem_univ _,hv⟩
  rw [P.cover] at hm
  exact (mem_sdiff.mp hm).2

theorem neighbour_inside_or_shore {i : ι} {v w : V}
    (hv : v ∈ P.blocks i) (e : G.Adj v w) : w ∈ Z ∨ w ∈ P.blocks i := by
  classical
  letI : DecidableEq V := Classical.decEq V
  by_cases hz : w ∈ Z
  · exact .inl hz
  · have hm : w ∈ (univ : Finset ι).biUnion P.blocks := by
      rw [P.cover]
      exact mem_sdiff.mpr ⟨mem_univ _,hz⟩
    obtain ⟨j,_,hw⟩ := mem_biUnion.mp hm
    have he : i = j := by
      by_contra hn
      exact P.noBetween i j hn v hv w hw e
    exact .inr (he.symm ▸ hw)

theorem block_degree_bound {i : ι} {v : V} (hv : v ∈ P.blocks i) :
    G.degree v + 1 ≤ Z.card + (P.blocks i).card := by
  classical
  have hsub : G.neighborFinset v ⊆ Z ∪ (P.blocks i).erase v := by
    intro w hw
    have e := (G.mem_neighborFinset v w).1 hw
    rcases neighbour_inside_or_shore P hv e with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_erase.mpr ⟨e.ne.symm,h⟩)
  have h := card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h
  have h' := card_union_le Z ((P.blocks i).erase v)
  rw [card_erase_of_mem hv] at h'
  have hp := card_pos.mpr (show (P.blocks i).Nonempty from ⟨v,hv⟩)
  omega

theorem shore_positive (hc : SevenCritical G) (hodd : ∀ i, Odd (P.blocks i).card)
    (hgap : Z.card + 2 ≤ Fintype.card ι) : 0 < Z.card := by
  classical
  by_contra hn
  have hz : Z = ∅ := card_eq_zero.mp (by omega)
  have hι : 1 < Fintype.card ι := by omega
  haveI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hι
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  have hne (a : ι) : (P.blocks a).Nonempty := card_pos.mp (by obtain ⟨k,hk⟩ := hodd a; omega)
  obtain ⟨v,hv⟩ := hne i
  obtain ⟨w,hw⟩ := hne j
  have hnot : w ∉ P.blocks i := fun h => disjoint_left.mp (P.disjoint hij) h hw
  obtain ⟨a,ha,b,hb,_,_,_,_,e,_,_⟩ :=
    hc.exists_two_crossing_edges (R := (↑(P.blocks i) : Set V)) ⟨v,hv⟩ ⟨w,hnot⟩
  rcases neighbour_inside_or_shore P ha e with hh | hh
  · rw [hz] at hh
    exact notMem_empty b hh
  · exact hb hh

end SmallEvenTutte
end Main7A2
