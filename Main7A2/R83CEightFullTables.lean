import Main7A2.R83CTwoTwoEight
open Main7 Finset
set_option maxHeartbeats 8000000
namespace Main7A2.EightFullTables

/-- Labels: 0,1 two-owners; 2..5 paired supports; 6..9 clean
vertices; 10..13 optional five-vertices. Type 0: clean C4.
Type 1: two fives joined and complete to clean. Type 2: K4 fives
and cross C8. Type 3: K4 fives and two cross C4s. -/
def key (x y : Fin 14) : Nat := min x.val y.val * 14 + max x.val y.val

def allowed (t : Fin 4) (x y : Fin 14) : Bool :=
  let a := min x.val y.val
  let b := max x.val y.val
  (a < b) && (
    (a < 2 && (b == 2+2*a || b == 3+2*a)) ||
    (2 ≤ a && a < 6 && (a == 2 || a == 4) && b == a+1) ||
    (2 ≤ a && a < 6 && 6 ≤ b && b < 10) ||
    (t.val == 0 && 6 ≤ a && b < 10 && (b == a+1 || (a == 6 && b == 9))) ||
    (t.val == 1 && ((6 ≤ a && a < 10 && 10 ≤ b && b < 12) || (a == 10 && b == 11))) ||
    (2 ≤ t.val && 10 ≤ a && b < 14) ||
    (2 ≤ t.val && 6 ≤ a && a < 10 && 10 ≤ b && b < 14 &&
      (b == a+4 || (t.val == 2 && b == 10+(a-6+1)%4) ||
        (t.val == 3 && b == 10+((a-6)/2)*2+(1-(a-6)%2)))))

def colour0 (k : Nat) : Fin 6 :=
  match k with
  | 2 => 0
  | 3 => 1
  | 18 => 1
  | 19 => 0
  | 31 => 2
  | 34 => 1
  | 35 => 3
  | 36 => 4
  | 37 => 5
  | 48 => 5
  | 49 => 0
  | 50 => 3
  | 51 => 4
  | 61 => 3
  | 62 => 0
  | 63 => 4
  | 64 => 5
  | 65 => 2
  | 76 => 4
  | 77 => 5
  | 78 => 2
  | 79 => 1
  | 91 => 2
  | 93 => 3
  | 106 => 1
  | 121 => 0
  | _ => 0

def colour1 (k : Nat) : Fin 6 :=
  match k with
  | 2 => 0
  | 3 => 1
  | 18 => 3
  | 19 => 0
  | 31 => 2
  | 34 => 1
  | 35 => 3
  | 36 => 4
  | 37 => 5
  | 48 => 5
  | 49 => 0
  | 50 => 3
  | 51 => 4
  | 61 => 5
  | 62 => 0
  | 63 => 4
  | 64 => 1
  | 65 => 2
  | 76 => 4
  | 77 => 1
  | 78 => 2
  | 79 => 3
  | 94 => 2
  | 95 => 3
  | 108 => 5
  | 109 => 2
  | 122 => 0
  | 123 => 5
  | 136 => 1
  | 137 => 0
  | 151 => 4
  | _ => 0

def colour2 (k : Nat) : Fin 6 :=
  match k with
  | 2 => 0
  | 3 => 1
  | 18 => 3
  | 19 => 2
  | 31 => 2
  | 34 => 1
  | 35 => 3
  | 36 => 4
  | 37 => 5
  | 48 => 5
  | 49 => 0
  | 50 => 3
  | 51 => 4
  | 61 => 5
  | 62 => 0
  | 63 => 4
  | 64 => 1
  | 65 => 2
  | 76 => 4
  | 77 => 1
  | 78 => 0
  | 79 => 3
  | 94 => 2
  | 95 => 3
  | 109 => 2
  | 110 => 5
  | 124 => 2
  | 125 => 5
  | 136 => 1
  | 139 => 0
  | 151 => 5
  | 152 => 4
  | 153 => 3
  | 166 => 0
  | 167 => 4
  | 181 => 1
  | _ => 0

def colour3 (k : Nat) : Fin 6 :=
  match k with
  | 2 => 0
  | 3 => 1
  | 18 => 3
  | 19 => 2
  | 31 => 2
  | 34 => 1
  | 35 => 3
  | 36 => 4
  | 37 => 5
  | 48 => 5
  | 49 => 0
  | 50 => 3
  | 51 => 4
  | 61 => 5
  | 62 => 0
  | 63 => 4
  | 64 => 1
  | 65 => 2
  | 76 => 4
  | 77 => 1
  | 78 => 0
  | 79 => 3
  | 94 => 2
  | 95 => 3
  | 108 => 5
  | 109 => 2
  | 124 => 2
  | 125 => 5
  | 138 => 1
  | 139 => 0
  | 151 => 4
  | 152 => 0
  | 153 => 3
  | 166 => 5
  | 167 => 1
  | 181 => 4
  | _ => 0

def colour (t : Fin 4) (x y : Fin 14) : Fin 6 :=
  match t.val with
  | 0 => colour0 (key x y)
  | 1 => colour1 (key x y)
  | 2 => colour2 (key x y)
  | _ => colour3 (key x y)

theorem colour_symm (t : Fin 4) (x y : Fin 14) : colour t x y=colour t y x := by
  have h : key x y=key y x := by unfold key; rw [min_comm,max_comm]
  unfold colour
  rw [h]

theorem proper0 : ∀ x y z : Fin 14, allowed 0 x y=true → allowed 0 x z=true →
    y≠z → colour 0 x y≠colour 0 x z := by decide
theorem proper1 : ∀ x y z : Fin 14, allowed 1 x y=true → allowed 1 x z=true →
    y≠z → colour 1 x y≠colour 1 x z := by decide
theorem proper2 : ∀ x y z : Fin 14, allowed 2 x y=true → allowed 2 x z=true →
    y≠z → colour 2 x y≠colour 2 x z := by decide
theorem proper3 : ∀ x y z : Fin 14, allowed 3 x y=true → allowed 3 x z=true →
    y≠z → colour 3 x y≠colour 3 x z := by decide

theorem table_proper (t : Fin 4) :
    ∀ x y z : Fin 14, allowed t x y=true → allowed t x z=true →
      y≠z → colour t x y≠colour t x z := by
  have h : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by
    have hlt := t.isLt
    have h' : t.val=0 ∨ t.val=1 ∨ t.val=2 ∨ t.val=3 := by omega
    rcases h' with h' | h' | h' | h' 
    · exact Or.inl (Fin.ext h')
    · exact Or.inr (Or.inl (Fin.ext h'))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h')))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h')))
  rcases h with rfl | rfl | rfl | rfl
  · exact proper0
  · exact proper1
  · exact proper2
  · exact proper3

theorem colour_of_labels {V : Type*} {G : SimpleGraph V} (t : Fin 4)
    (f : V ↪ Fin 14) (hf : ∀ x y, G.Adj x y → allowed t (f x) (f y)=true) :
    HasKColouring G 6 := by
  refine ⟨⟨fun {x y} _ => colour t (f x) (f y),?_,?_⟩⟩
  · intro x y e
    exact colour_symm t _ _
  · intro x y z e e' hne
    exact table_proper t (f x) (f y) (f z) (hf x y e) (hf x z e') (fun h => hne (f.injective h))

end Main7A2.EightFullTables
#print axioms Main7A2.EightFullTables.proper0
#print axioms Main7A2.EightFullTables.proper1
#print axioms Main7A2.EightFullTables.proper2
#print axioms Main7A2.EightFullTables.proper3
#print axioms Main7A2.EightFullTables.colour_of_labels
