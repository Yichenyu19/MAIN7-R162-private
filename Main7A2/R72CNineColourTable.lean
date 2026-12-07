import Main7A2.R71CChooseHighNeighbour
import Main7A2.AuditR95TripleClosed
open Main7 Finset
namespace Main7A2.NineTable
/-- Physical labels: a0,a1,a2,p1,p2,q0,q1,q2,f. -/
def allowed (x y : Fin 9) : Bool :=
  (x != y) && (
    (3 ≤ x.val && x.val ≤ 7 && 3 ≤ y.val && y.val ≤ 7) ||
    (x.val < 3 && 3 ≤ y.val && y.val ≤ 7 && y.val != x.val+5) ||
    (y.val < 3 && 3 ≤ x.val && x.val ≤ 7 && x.val != y.val+5) ||
    (x.val == 8 && (y.val < 3 || (5 ≤ y.val && y.val ≤ 7))) ||
    (y.val == 8 && (x.val < 3 || (5 ≤ x.val && x.val ≤ 7))))

def tableKey (x y : Fin 9) : Nat := min x.val y.val * 9 + max x.val y.val

/-- The seven matchings in the original A2 table. -/
def colour (x y : Fin 9) : Fin 7 :=
  match tableKey x y with
  | 3 => 6
  | 4 => 2
  | 6 => 0
  | 7 => 4
  | 8 => 1
  | 12 => 4
  | 13 => 3
  | 14 => 5
  | 16 => 0
  | 17 => 2
  | 21 => 5
  | 22 => 1
  | 23 => 0
  | 24 => 6
  | 26 => 3
  | 31 => 0
  | 32 => 1
  | 33 => 2
  | 34 => 3
  | 41 => 6
  | 42 => 4
  | 43 => 5
  | 51 => 3
  | 52 => 2
  | 53 => 4
  | 61 => 1
  | 62 => 5
  | 71 => 6
  | _ => 0

theorem colour_symm (x y : Fin 9) : colour x y=colour y x := by
  unfold colour tableKey
  rw [min_comm,max_comm]

/-- Ordinary kernel reduction checks every triple; no native_decide. -/
theorem table_proper : ∀ x y z : Fin 9, allowed x y=true → allowed x z=true →
    y≠z → colour x y≠colour x z := by decide

/-- Verify the table explicitly against all the edges of a physical
graph labelled by the nine manuscript vertices. -/
theorem colour_of_labels {V : Type*} {G : SimpleGraph V}
    (f : V ↪ Fin 9) (hf : ∀ x y, G.Adj x y → allowed (f x) (f y)=true) :
    HasKColouring G 7 := by
  refine ⟨⟨fun {x y} _ => colour (f x) (f y),?_,?_⟩⟩
  · intro x y e
    exact colour_symm _ _
  · intro x y z e e' hne
    exact table_proper (f x) (f y) (f z) (hf x y e) (hf x z e') (fun h => hne (f.injective h))

theorem labels_impossible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hc : SevenCritical G)
    (f : V ↪ Fin 9) (hf : ∀ x y, G.Adj x y → allowed (f x) (f y)=true) : False :=
  hc.no_seven_colour (colour_of_labels f hf)

end Main7A2.NineTable
#print axioms Main7A2.NineTable.table_proper
#print axioms Main7A2.NineTable.colour_of_labels
#print axioms Main7A2.NineTable.labels_impossible
