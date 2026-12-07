import Main7.EdgeColoring
import Mathlib.Data.Fintype.Fin
import Lean.Elab.Tactic.Omega
namespace Main7A2.Lean1SmallEight
open Main7
def edgeColourCode (v w : Fin 8) : Nat :=
  let a := min v.val w.val
  let b := max v.val w.val
  match a,b with
  | 0,3 => 0 | 0,4 => 1 | 0,5 => 2
  | 1,2 => 2 | 1,5 => 4 | 1,6 => 1 | 1,7 => 0
  | 2,3 => 1 | 2,4 => 5 | 2,6 => 0 | 2,7 => 3
  | 3,4 => 2 | 3,5 => 3 | 3,6 => 4 | 3,7 => 5
  | 4,5 => 0 | 4,6 => 3 | 4,7 => 4
  | 5,6 => 5 | 5,7 => 1 | 6,7 => 2
  | _,_ => 6
theorem code_symm : ∀ v w : Fin 8, edgeColourCode v w = edgeColourCode w v := by decide
theorem code_loop : ∀ v : Fin 8, ¬ edgeColourCode v v < 6 := by decide
theorem code_proper : ∀ v w z : Fin 8,
    edgeColourCode v w < 6 → edgeColourCode v z < 6 → w ≠ z →
      edgeColourCode v w ≠ edgeColourCode v z := by decide
def template : SimpleGraph (Fin 8) where
  Adj v w := edgeColourCode v w < 6
  symm := ⟨fun {v w} h => code_symm v w ▸ h⟩
  loopless := ⟨code_loop⟩
theorem template_colourable : HasKColouring template 6 := by
  refine ⟨⟨fun {_ _} h => ⟨_,h⟩, ?_, ?_⟩⟩
  · intro v w h
    apply Fin.ext
    exact code_symm v w
  · intro v w z h e hn he
    exact code_proper v w z h e hn (congrArg Fin.val he)
theorem colour_of_embedding {V : Type*} (G : SimpleGraph V)
    (f : V → Fin 8) (hinj : Function.Injective f)
    (he : ∀ {v w}, G.Adj v w → template.Adj (f v) (f w)) :
    HasKColouring G 6 := by
  obtain ⟨c⟩ := template_colourable
  exact ⟨⟨fun {_ _} h => c.colour (he h),
    fun {_ _} h => c.symmetric (he h),
    fun {_ _ _} h e hn => c.proper (he h) (he e) (fun h => hn (hinj h))⟩⟩
end Main7A2.Lean1SmallEight
#print axioms Main7A2.Lean1SmallEight.template_colourable
#print axioms Main7A2.Lean1SmallEight.colour_of_embedding
