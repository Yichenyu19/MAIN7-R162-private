import Main7A2.CollabOneTwoFourGraphCode
import Main7A2.CollabOneTwoFourCanonicalSort
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Main7A2.Collab
open SixDensityLocal OneTwoCertificates

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem countTrue_adj_right {n : Nat} (S : Finset V) (e : Fin n ≃ S) (v : V) :
    (countTrue (fun i : Fin n => decide (G.Adj v (e i : V))) : ℤ)=
      neighboursIn G S v := by
  have hh := indexed_countTrue S e (G.Adj v)
  rw [r35c_neighboursIn_card]
  exact_mod_cast hh

theorem countTrue_adj_left {n : Nat} (S : Finset V) (e : Fin n ≃ S) (v : V) :
    (countTrue (fun i : Fin n => decide (G.Adj (e i : V) v)) : ℤ)=
      neighboursIn G S v := by
  have hh := indexed_countTrue S e (G.Adj v)
  have hEq : (fun i : Fin n => decide (G.Adj (e i : V) v)) =
      (fun i : Fin n => decide (G.Adj v (e i : V))) := by
    funext i
    by_cases h : G.Adj (e i : V) v
    · simp [h,h.symm]
    · have h' : ¬G.Adj v (e i : V) := fun h' => h h'.symm
      simp [h,h']
  rw [r35c_neighboursIn_card]
  rw [hEq]
  exact_mod_cast hh

theorem canonR4_degree (t : Fin 3) (i : Fin 3) :
    countTrue (fun j : Fin 3 => canonR4 t i j) =
      if t.val=0 && (i.val=0 || i.val=2) then 1 else 2 := by
  fin_cases t <;> fin_cases i <;> decide

theorem canonW4_degree (t : Fin 3) (i : Fin 4) :
    countTrue (fun j : Fin 4 => canonW4 t i j) =
      if t.val=1 && (i.val=0 || i.val=1) then 2 else 3 := by
  fin_cases t <;> fin_cases i <;> decide

theorem canonC4_degree (t : Fin 3) (i : Fin 4) :
    countTrue (fun j : Fin 4 => canonC4 t i j) =
      if t.val=2 && (i.val=0 || i.val=1) then 1 else 0 := by
  fin_cases t <;> fin_cases i <;> decide

end Main7A2.Collab
#print axioms Main7A2.Collab.countTrue_adj_right
#print axioms Main7A2.Collab.countTrue_adj_left
#print axioms Main7A2.Collab.canonR4_degree
#print axioms Main7A2.Collab.canonW4_degree
#print axioms Main7A2.Collab.canonC4_degree
