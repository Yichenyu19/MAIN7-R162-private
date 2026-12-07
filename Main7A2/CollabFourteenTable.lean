import Main7A2.CollabSixTwoCubicFive
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
namespace Main7A2.Collab.FourteenTable
open Main7
abbrev Label := Fin 14
/-- 36 actual edges, with their six-colour certificate. -/
def rows : List (Nat × Nat × Fin 6) :=
  [(0,2,0),
   (0,3,1),
   (1,4,3),
   (1,5,2),
   (2,3,2),
   (2,6,1),
   (2,7,3),
   (2,8,4),
   (2,9,5),
   (3,6,5),
   (3,7,0),
   (3,8,3),
   (3,9,4),
   (4,5,5),
   (4,6,0),
   (4,7,4),
   (4,8,1),
   (4,9,2),
   (5,6,4),
   (5,7,1),
   (5,8,0),
   (5,9,3),
   (6,11,2),
   (6,13,3),
   (7,10,5),
   (7,13,2),
   (8,10,2),
   (8,11,5),
   (9,10,0),
   (9,11,1),
   (10,11,3),
   (10,12,1),
   (10,13,4),
   (11,12,4),
   (11,13,0),
   (12,13,5)]
def allowed (x y : Label) : Bool :=
  rows.any (fun e => e.1 == min x.val y.val && e.2.1 == max x.val y.val)
def colour (x y : Label) : Fin 6 :=
  ((rows.find? (fun e => e.1 == min x.val y.val && e.2.1 == max x.val y.val)).map (fun e => e.2.2)).getD 0
theorem colour_symm : ∀ x y : Label, colour x y = colour y x := by decide
theorem table_proper : ∀ x y z : Label, allowed x y=true → allowed x z=true →
    y≠z → colour x y≠colour x z := by decide
theorem colour_of_labels {V : Type*} {G : SimpleGraph V}
    (f : V ↪ Label) (hf : ∀ x y, G.Adj x y → allowed (f x) (f y)=true) :
    HasKColouring G 6 := by
  refine ⟨⟨fun {x y} _ => colour (f x) (f y),?_,?_⟩⟩
  · intro x y e
    exact colour_symm _ _
  · intro x y z e e' hne
    exact table_proper (f x) (f y) (f z) (hf x y e) (hf x z e') (fun h => hne (f.injective h))
end Main7A2.Collab.FourteenTable
#print axioms Main7A2.Collab.FourteenTable.table_proper
#print axioms Main7A2.Collab.FourteenTable.colour_of_labels
