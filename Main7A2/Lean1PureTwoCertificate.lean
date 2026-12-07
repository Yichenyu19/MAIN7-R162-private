import Main7.EdgeColoring
import Mathlib.Data.Fintype.Fin
namespace Main7A2.Lean1PureTwo
open Main7

/-- K6 with two disjoint cubic stars. Cross edges use three
Latin-square colours; the two triangles and their stars use the
other three colours. -/
def twoCode (v w : Fin 8) : Nat :=
  let a := min v.val w.val
  let b := max v.val w.val
  match a,b with
  | 0,2 => 5 | 0,3 => 4 | 0,4 => 3
  | 1,5 => 5 | 1,6 => 4 | 1,7 => 3
  | 2,3 => 3 | 2,4 => 4 | 3,4 => 5
  | 5,6 => 3 | 5,7 => 4 | 6,7 => 5
  | 2,5 => 0 | 2,6 => 1 | 2,7 => 2
  | 3,5 => 1 | 3,6 => 2 | 3,7 => 0
  | 4,5 => 2 | 4,6 => 0 | 4,7 => 1
  | _,_ => 6

theorem two_symm : ∀ v w : Fin 8,twoCode v w=twoCode w v := by decide
theorem two_loop : ∀ v : Fin 8,¬twoCode v v<6 := by decide
theorem two_proper : ∀ v w z : Fin 8,
    twoCode v w<6 → twoCode v z<6 → w≠z → twoCode v w≠twoCode v z := by decide

def twoTemplate : SimpleGraph (Fin 8) where
  Adj v w := twoCode v w<6
  symm := ⟨fun {v w} h => two_symm v w ▸ h⟩
  loopless := ⟨two_loop⟩

theorem two_template_colourable : HasKColouring twoTemplate 6 := by
  refine ⟨⟨fun {_ _} h => ⟨_,h⟩,?_,?_⟩⟩
  · intro v w h
    apply Fin.ext
    exact two_symm v w
  · intro v w z h e hn he
    exact two_proper v w z h e hn (congrArg Fin.val he)

theorem two_colour_of_embedding {V : Type*} (G : SimpleGraph V)
    (f : V → Fin 8) (hinj : Function.Injective f)
    (he : ∀ {v w}, G.Adj v w → twoTemplate.Adj (f v) (f w)) :
    HasKColouring G 6 := by
  obtain ⟨c⟩ := two_template_colourable
  exact ⟨⟨fun {_ _} h => c.colour (he h),
    fun {_ _} h => c.symmetric (he h),
    fun {_ _ _} h e hn => c.proper (he h) (he e) (fun h => hn (hinj h))⟩⟩

end Main7A2.Lean1PureTwo
#print axioms Main7A2.Lean1PureTwo.two_template_colourable
#print axioms Main7A2.Lean1PureTwo.two_colour_of_embedding
