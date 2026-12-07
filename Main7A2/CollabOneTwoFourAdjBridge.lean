import Main7A2.CollabOneTwoFourRowBridge
namespace Main7A2.Collab.OneTwoCertificates

def rLabel4 (i : Fin 3) : Fin 11 := ⟨i.val,by omega⟩
def cLabel4 (i : Fin 4) : Fin 11 := ⟨3+i.val,by omega⟩
def wLabel4 (i : Fin 4) : Fin 11 := ⟨7+i.val,by omega⟩

theorem residualAdj4_symm (t : Fin 3) (r : RRows4) (w : WRows4) (i j : Fin 11) :
    residualAdj4 t r w i j=residualAdj4 t r w j i := by
  simp only [residualAdj4,Nat.min_comm i.val j.val,Nat.max_comm i.val j.val]

theorem residualAdj4_RR (t : Fin 3) (r : RRows4) (w : WRows4) (i j : Fin 3) :
    residualAdj4 t r w (rLabel4 i) (rLabel4 j)=canonR4 t i j := by
  fin_cases t <;> fin_cases i <;> fin_cases j <;> rfl

theorem residualAdj4_CC (t : Fin 3) (r : RRows4) (w : WRows4) (i j : Fin 4) :
    residualAdj4 t r w (cLabel4 i) (cLabel4 j)=canonC4 t i j := by
  fin_cases t <;> fin_cases i <;> fin_cases j <;> rfl

theorem residualAdj4_WW (t : Fin 3) (r : RRows4) (w : WRows4) (i j : Fin 4) :
    residualAdj4 t r w (wLabel4 i) (wLabel4 j)=canonW4 t i j := by
  fin_cases t <;> fin_cases i <;> fin_cases j <;> rfl

theorem residualAdj4_RC (t : Fin 3) (r : RRows4) (w : WRows4) (i : Fin 3) (j : Fin 4) :
    residualAdj4 t r w (rLabel4 i) (cLabel4 j)=(maskR4 r i).val.testBit j.val := by
  fin_cases i <;> fin_cases j <;> rfl

theorem residualAdj4_WC (t : Fin 3) (r : RRows4) (w : WRows4) (i j : Fin 4) :
    residualAdj4 t r w (wLabel4 i) (cLabel4 j)=(maskW4 w i).val.testBit j.val := by
  fin_cases i <;> fin_cases j <;> rfl

end Main7A2.Collab.OneTwoCertificates
#print axioms Main7A2.Collab.OneTwoCertificates.residualAdj4_RC
#print axioms Main7A2.Collab.OneTwoCertificates.residualAdj4_WC
