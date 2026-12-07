import Main7A2.R73COddHighClosed
import Main7A2.CollabDoubleDeleteNear
import Main7A2.CollabNearTutte
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Physical odd blocks in G minus the two specified high vertices
and the additional Tutte shore. Even components need not be listed:
all vertices outside the shore and the odd blocks form the residual. -/
structure ReserveObstruction (G : SimpleGraph V) [DecidableRel G.Adj]
    (q q' : V) (ι : Type*) [Fintype ι] where
  shore : Finset V
  blocks : ι → Finset V
  left_mem : q ∈ shore
  right_mem : q' ∈ shore
  count : Fintype.card ι + 1 = shore.card
  disjoint : Pairwise (fun i j => Disjoint (blocks i) (blocks j))
  outside : ∀ i, Disjoint (blocks i) shore
  odd : ∀ i, Odd (blocks i).card
  closed : ∀ i v, v ∈ blocks i → ∀ w, G.Adj v w → w ∈ shore ∨ w ∈ blocks i
  no_reserve : ∀ i v, v ∈ blocks i → v ∉ ReserveFive G q

namespace ReserveObstruction
variable {q q' : V} {ι : Type*} [Fintype ι] (P : ReserveObstruction G q q' ι)

def union : Finset V := univ.biUnion P.blocks

theorem mem_union_iff {v : V} : v ∈ P.union ↔ ∃ i, v ∈ P.blocks i := by
  simp [union]

theorem union_disjoint : Disjoint P.union P.shore := by
  apply disjoint_left.mpr
  intro v hv hz
  obtain ⟨i,hi⟩ := P.mem_union_iff.mp hv
  exact disjoint_left.mp (P.outside i) hi hz

theorem card_union : P.union.card = ∑ i, (P.blocks i).card := by
  unfold union
  exact card_biUnion (fun i _ j _ hij => P.disjoint hij)

theorem total_bound : P.shore.card + P.union.card ≤ Fintype.card V := by
  have h := card_le_card (subset_univ (P.union ∪ P.shore))
  rw [card_union_of_disjoint P.union_disjoint,card_univ] at h
  omega

theorem block_pos (i : ι) : 0 < (P.blocks i).card := by
  obtain ⟨k,hk⟩ := P.odd i
  omega

theorem degree_bound {i : ι} {v : V} (hv : v ∈ P.blocks i) :
    G.degree v + 1 ≤ P.shore.card + (P.blocks i).card := by
  have hs : G.neighborFinset v ⊆ P.shore ∪ (P.blocks i).erase v := by
    intro w hw
    have e := (G.mem_neighborFinset v w).1 hw
    rcases P.closed i v hv w e with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_erase.mpr ⟨e.ne.symm,h⟩)
  have hd : Disjoint P.shore ((P.blocks i).erase v) :=
    P.outside i |>.symm.mono_right (erase_subset _ _)
  have hh := card_le_card hs
  rw [card_union_of_disjoint hd,card_erase_of_mem hv,SimpleGraph.card_neighborFinset_eq_degree] at hh
  have hp := P.block_pos i
  omega

theorem five_union_cap (hb : ∃ b, G.Adj q b ∧ G.degree b=5) : (P.union.filter (fun v => G.degree v=5)).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxU,hx5⟩ := mem_filter.mp hx
  obtain ⟨hyU,hy5⟩ := mem_filter.mp hy
  obtain ⟨i,hi⟩ := P.mem_union_iff.mp hxU
  obtain ⟨j,hj⟩ := P.mem_union_iff.mp hyU
  by_contra hne
  have hnx := P.no_reserve i x hi
  have hny := P.no_reserve j y hj
  obtain ⟨b,eb,hb5⟩ := hb
  by_cases hbx : b=x
  · exact hny ⟨hy5,b,hb5,eb,hbx.trans_ne hne⟩
  · exact hnx ⟨hx5,b,hb5,eb,hbx⟩

end ReserveObstruction
end Main7A2

#print axioms Main7A2.ReserveObstruction.degree_bound
#print axioms Main7A2.ReserveObstruction.five_union_cap
