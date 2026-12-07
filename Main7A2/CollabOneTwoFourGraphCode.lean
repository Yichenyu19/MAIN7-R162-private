import Main7A2.CollabOneTwoFourPopulation
import Main7A2.CollabOneTwoFourCanonicalCore
open Main7 Finset
open scoped BigOperators
namespace Main7A2.Collab
open OneTwoCertificates

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def liftAdj3 (S : Finset V) (e : Fin 3 ≃ S) (i j : Fin 7) : Bool :=
  if hi : i.val<3 then
    if hj : j.val<3 then decide (G.Adj (e ⟨i.val,hi⟩ : V) (e ⟨j.val,hj⟩ : V))
    else false
  else false

theorem liftAdj3_symm (S : Finset V) (e : Fin 3 ≃ S)
    (hs : ∀ x y, G.Adj x y → G.Adj y x) :
    ∀ i j, liftAdj3 (G:=G) S e i j=liftAdj3 (G:=G) S e j i := by
  intro i j
  by_cases hi : i.val<3
  · by_cases hj : j.val<3
    · by_cases h : G.Adj (e ⟨i.val,hi⟩ : V) (e ⟨j.val,hj⟩ : V)
      · have h' := hs _ _ h
        simp [liftAdj3,hi,hj,h,h']
      · have h' : ¬G.Adj (e ⟨j.val,hj⟩ : V) (e ⟨i.val,hi⟩ : V) := fun h' => h (hs _ _ h')
        simp [liftAdj3,hi,hj,h,h']
    · simp [liftAdj3,hi,hj]
  · by_cases hj : j.val<3 <;> simp [liftAdj3,hi,hj]

theorem liftAdj3_diag (S : Finset V) (e : Fin 3 ≃ S)
    (hd : ∀ x, ¬G.Adj x x) :
    ∀ i, liftAdj3 (G:=G) S e i i=false := by
  intro i
  by_cases hi : i.val<3
  · simp only [liftAdj3, dif_pos hi, dif_pos hi]
    simp [liftAdj3,hi]
  · simp [liftAdj3,hi]

def graphCode3 (S : Finset V) (e : Fin 3 ≃ S) : Fin 8 :=
  rrCode (liftAdj3 (G:=G) S e)

theorem graphCode3_exact (S : Finset V) (e : Fin 3 ≃ S)
    (hs : ∀ x y, G.Adj x y → G.Adj y x)
    (hd : ∀ x, ¬G.Adj x x) (i j : Fin 3) :
    rrBit (graphCode3 (G:=G) S e) i j=decide (G.Adj (e i : V) (e j : V)) := by
  change rrBit (rrCode (liftAdj3 (G:=G) S e)) i j=decide (G.Adj (e i : V) (e j : V))
  rw [rrCode_exact (liftAdj3 (G:=G) S e) (liftAdj3_symm (G:=G) S e hs)
    (liftAdj3_diag (G:=G) S e hd)]
  have hi : (ri i).val<3 := by simp [ri]
  have hj : (ri j).val<3 := by simp [ri]
  simp only [liftAdj3, dif_pos hi, dif_pos hj]
  have hi' : (⟨(ri i).val,hi⟩ : Fin 3)=i := Fin.ext rfl
  have hj' : (⟨(ri j).val,hj⟩ : Fin 3)=j := Fin.ext rfl
  rw [hi',hj']
def liftAdj4 (S : Finset V) (e : Fin 4 ≃ S) (i j : Fin 7) : Bool :=
  if hi : i.val≥3 then
    if hj : j.val≥3 then decide (G.Adj (e ⟨i.val-3,by omega⟩ : V) (e ⟨j.val-3,by omega⟩ : V))
    else false
  else false

theorem liftAdj4_symm (S : Finset V) (e : Fin 4 ≃ S)
    (hs : ∀ x y, G.Adj x y → G.Adj y x) :
    ∀ i j, liftAdj4 (G:=G) S e i j=liftAdj4 (G:=G) S e j i := by
  intro i j
  by_cases hi : i.val≥3
  · by_cases hj : j.val≥3
    · by_cases h : G.Adj (e ⟨i.val-3,by omega⟩ : V) (e ⟨j.val-3,by omega⟩ : V)
      · have h' := hs _ _ h
        simp [liftAdj4,hi,hj,h,h']
      · have h' : ¬G.Adj (e ⟨j.val-3,by omega⟩ : V) (e ⟨i.val-3,by omega⟩ : V) := fun h' => h (hs _ _ h')
        simp [liftAdj4,hi,hj,h,h']
    · simp [liftAdj4,hi,hj]
  · by_cases hj : j.val≥3 <;> simp [liftAdj4,hi,hj]

theorem liftAdj4_diag (S : Finset V) (e : Fin 4 ≃ S)
    (hd : ∀ x, ¬G.Adj x x) :
    ∀ i, liftAdj4 (G:=G) S e i i=false := by
  intro i
  by_cases hi : i.val≥3
  · simp only [liftAdj4, dif_pos hi, dif_pos hi]
    simp [liftAdj4,hi]
  · simp [liftAdj4,hi]

def graphCode4 (S : Finset V) (e : Fin 4 ≃ S) : Fin 64 :=
  ccCode (liftAdj4 (G:=G) S e)

theorem graphCode4_exact (S : Finset V) (e : Fin 4 ≃ S)
    (hs : ∀ x y, G.Adj x y → G.Adj y x)
    (hd : ∀ x, ¬G.Adj x x) (i j : Fin 4) :
    ccBit (graphCode4 (G:=G) S e) i j=decide (G.Adj (e i : V) (e j : V)) := by
  change ccBit (ccCode (liftAdj4 (G:=G) S e)) i j=decide (G.Adj (e i : V) (e j : V))
  rw [ccCode_exact (liftAdj4 (G:=G) S e) (liftAdj4_symm (G:=G) S e hs)
    (liftAdj4_diag (G:=G) S e hd)]
  have hi : (ci i).val≥3 := by simp [ci]
  have hj : (ci j).val≥3 := by simp [ci]
  simp only [liftAdj4, dif_pos hi, dif_pos hj]
  have hi' : (⟨(ci i).val-3,by omega⟩ : Fin 4)=i := Fin.ext (by simp [ci])
  have hj' : (⟨(ci j).val-3,by omega⟩ : Fin 4)=j := Fin.ext (by simp [ci])
  rw [hi',hj']
theorem rrRows_sum (r : Fin 8) :
    (∑ i : Fin 3, countTrue (fun j : Fin 3 => rrBit r i j)) =
      2*edgeCount3Code r := by fin_cases r <;> decide

theorem ccRows_sum (c : Fin 64) :
    (∑ i : Fin 4, countTrue (fun j : Fin 4 => ccBit c i j)) =
      2*edgeCount4Code c := by fin_cases c <;> decide

theorem maskDegree4_pack (b : Fin 4 → Bool) :
    maskDegree4 (pack4 (b 0) (b 1) (b 2) (b 3))=countTrue b := by
  change countTrue (fun j : Fin 4 => (pack4 (b 0) (b 1) (b 2) (b 3)).val.testBit j.val)=countTrue b
  rw [countTrue_eq_card,countTrue_eq_card]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rcases pack4_bits (b 0) (b 1) (b 2) (b 3) with ⟨h0,h1,h2,h3⟩
  fin_cases j <;> simp [h0,h1,h2,h3]
theorem pack4_bit (b : Fin 4 → Bool) (j : Fin 4) :
    (pack4 (b 0) (b 1) (b 2) (b 3)).val.testBit j.val=b j := by
  rcases pack4_bits (b 0) (b 1) (b 2) (b 3) with ⟨h0,h1,h2,h3⟩
  fin_cases j <;> simp [h0,h1,h2,h3]

theorem sum_rows_eq_edgesBetween {n : Nat} (S : Finset V) (e : Fin n ≃ S) :
    (∑ i : Fin n, (countTrue (fun j : Fin n => decide (G.Adj (e i : V) (e j : V))) : ℤ)) =
      edgesBetween G S S := by
  have hrow (i : Fin n) :
      (countTrue (fun j : Fin n => decide (G.Adj (e i : V) (e j : V))) : ℤ)=
        neighboursIn G S (e i : V) := by
    have hh := indexed_countTrue S e (G.Adj (e i : V))
    rw [r35c_neighboursIn_card]
    exact_mod_cast hh
  calc
    _ = ∑ i : Fin n, neighboursIn G S (e i : V) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hrow i
    _ = ∑ v : S, neighboursIn G S (v : V) := by
      exact Equiv.sum_comp e (fun v : S => neighboursIn G S (v : V))
    _ = edgesBetween G S S := by
      unfold edgesBetween
      exact Finset.sum_coe_sort S (fun v => neighboursIn G S v)

theorem graphCode3_edgeCount (S : Finset V) (e : Fin 3 ≃ S) :
    edgeCount3Code (graphCode3 (G:=G) S e)=internalEdges G S := by
  have hs : ∀ x y, G.Adj x y → G.Adj y x := fun _ _ h => h.symm
  have hd : ∀ x, ¬G.Adj x x := by intro x h; simpa using h
  have hsum : (∑ i : Fin 3, (countTrue (fun j : Fin 3 =>
      rrBit (graphCode3 (G:=G) S e) i j) : ℤ))=edgesBetween G S S := by
    simpa only [graphCode3_exact (G:=G) S e hs hd] using
      (sum_rows_eq_edgesBetween (G:=G) S e)
  have hrows : (∑ i : Fin 3, (countTrue (fun j : Fin 3 =>
      rrBit (graphCode3 (G:=G) S e) i j) : ℤ))=
      2*(edgeCount3Code (graphCode3 (G:=G) S e) : ℤ) := by
    exact_mod_cast rrRows_sum (graphCode3 (G:=G) S e)
  have htwice := internal_twice (G:=G) S
  omega

theorem graphCode4_edgeCount (S : Finset V) (e : Fin 4 ≃ S) :
    edgeCount4Code (graphCode4 (G:=G) S e)=internalEdges G S := by
  have hs : ∀ x y, G.Adj x y → G.Adj y x := fun _ _ h => h.symm
  have hd : ∀ x, ¬G.Adj x x := by intro x h; simpa using h
  have hsum : (∑ i : Fin 4, (countTrue (fun j : Fin 4 =>
      ccBit (graphCode4 (G:=G) S e) i j) : ℤ))=edgesBetween G S S := by
    simpa only [graphCode4_exact (G:=G) S e hs hd] using
      (sum_rows_eq_edgesBetween (G:=G) S e)
  have hrows : (∑ i : Fin 4, (countTrue (fun j : Fin 4 =>
      ccBit (graphCode4 (G:=G) S e) i j) : ℤ))=
      2*(edgeCount4Code (graphCode4 (G:=G) S e) : ℤ) := by
    exact_mod_cast ccRows_sum (graphCode4 (G:=G) S e)
  have htwice := internal_twice (G:=G) S
  omega

end Main7A2.Collab
#print axioms Main7A2.Collab.graphCode3_exact
#print axioms Main7A2.Collab.graphCode4_exact
#print axioms Main7A2.Collab.rrRows_sum
#print axioms Main7A2.Collab.ccRows_sum
#print axioms Main7A2.Collab.maskDegree4_pack
#print axioms Main7A2.Collab.sum_rows_eq_edgesBetween



