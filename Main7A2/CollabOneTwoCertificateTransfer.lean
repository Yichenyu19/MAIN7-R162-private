import Main7A2.CollabOneTwoCertificates
namespace Main7A2.Collab.OneTwoCertificates
open Main7

theorem all_tables_ok (m : List Nat)
    (hm : m∈tables0 ∨ m∈tables2 ∨ m∈tables4) : matrixOK m=true := by
  rcases hm with h|h|h
  · exact List.all_eq_true.mp tables0_ok m h
  · exact List.all_eq_true.mp tables2_ok m h
  · exact List.all_eq_true.mp tables4_ok m h

theorem matrix_proper (m : List Nat) (hm : matrixOK m=true)
    (i j k : Fin 16) (hj : digit m i j≠0) (hk : digit m i k≠0)
    (hne : j≠k) : digit m i j≠digit m i k :=
  rowOK_proper m i j k (List.all_eq_true.mp hm i (by simp)) hj hk hne

def colour (m : List Nat) (i j : Fin 16) : Fin 6 :=
  ⟨digit m i j-1,by
    have h : digit m i j<7 := Nat.mod_lt _ (by decide)
    omega⟩

theorem colour_of_matrix {V : Type*} {G : SimpleGraph V}
    (m : List Nat) (hm : matrixOK m=true) (f : V ↪ Fin 16)
    (hf : ∀ x y, G.Adj x y → digit m (f x) (f y)≠0) :
    HasKColouring G 6 := by
  refine ⟨⟨fun {x y} _ => colour m (f x) (f y),?_,?_⟩⟩
  · intro x y e
    apply Fin.ext
    change digit m (f x) (f y)-1=digit m (f y) (f x)-1
    rw [digit_symm]
  · intro x y z e e' hne he
    have h := congrArg Fin.val he
    change digit m (f x) (f y)-1=digit m (f x) (f z)-1 at h
    have hy := hf x y e
    have hz := hf x z e'
    exact matrix_proper m hm (f x) (f y) (f z) hy hz
      (fun h => hne (f.injective h)) (by omega)

theorem colour_of_listed_matrix {V : Type*} {G : SimpleGraph V}
    (m : List Nat) (hm : m∈tables0 ∨ m∈tables2 ∨ m∈tables4)
    (f : V ↪ Fin 16)
    (hf : ∀ x y, G.Adj x y → digit m (f x) (f y)≠0) :
    HasKColouring G 6 :=
  colour_of_matrix m (all_tables_ok m hm) f hf

end Main7A2.Collab.OneTwoCertificates
#print axioms Main7A2.Collab.OneTwoCertificates.colour_of_listed_matrix
