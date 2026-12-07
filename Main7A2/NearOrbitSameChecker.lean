import Main7A2.NearOrbitSameRows
open Main7 Finset
namespace Main7A2.NearOrbit

def rowA (r : SameRow) : C := ⟨r.2.2.2.2.1 % 7,Nat.mod_lt _ (by decide)⟩
def rowB (r : SameRow) : C := ⟨r.2.2.2.2.2.1 % 7,Nat.mod_lt _ (by decide)⟩
def rowPivot (r : SameRow) : I := ⟨r.2.2.2.2.2.2 % 6,Nat.mod_lt _ (by decide)⟩

def sameRowOK (r : SameRow) : Prop :=
  rowA r ≠ rowB r ∧ rowPivot r ∈ active true ∧
  ∀ K ∈ (active true).powerset,
    (rowState r).Admissible true (rowA r) (rowB r) (rowPivot r) K →
    (rowState r).rootOK true (rowA r) (rowB r) K →
    ((rowState r).swap true (rowA r) (rowB r) K).Valid true 3 3 →
    sameRank ((rowState r).swap true (rowA r) (rowB r) K).normalized <
      sameRank (rowState r)

instance (r : SameRow) : Decidable (sameRowOK r) := by
  unfold sameRowOK
  infer_instance

def sameCheckRow (r : SameRow) : Bool := decide (sameRowOK r)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem same_first_eight : (sameRows.take 8).all sameCheckRow = true := by decide

def sameCovers (m l : C) (Z : Finset C) : Prop :=
  (normalizedState m l Z Z).Valid true 3 3 →
    ∃ r ∈ sameRows, rowState r = normalizedState m l Z Z

instance (m l : C) (Z : Finset C) : Decidable (sameCovers m l Z) := by
  unfold sameCovers
  infer_instance

def sameCoverZ (Z : Finset C) : Prop := ∀ m l : C, sameCovers m l Z
instance (Z : Finset C) : Decidable (sameCoverZ Z) := by
  unfold sameCoverZ
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem same_cover_pilot : sameCoverZ {0,4,5,6} := by decide

end Main7A2.NearOrbit
