import Main7A2.CollabOneTwoFourNormalize
namespace Main7A2.Collab.OneTwoCertificates

def makeR4 (f : Fin 3 → Fin 16) : RRows4 := (f 0,f 1,f 2)
def makeW4 (f : Fin 4 → Fin 16) : WRows4 := (f 0,f 1,f 2,f 3)
theorem mask_makeR4 (f : Fin 3 → Fin 16) (i : Fin 3) :
    maskR4 (makeR4 f) i=f i := by
  fin_cases i <;> rfl
theorem mask_makeW4 (f : Fin 4 → Fin 16) (i : Fin 4) :
    maskW4 (makeW4 f) i=f i := by
  fin_cases i <;> rfl

theorem mem_masks4 (a : Fin 16) (d : Nat) :
    a∈masks4 d ↔ maskDegree4 a=d := by
  simp [masks4]

theorem makeR4_mem (t : Fin 3) (f : Fin 3 → Fin 16)
    (hs : sortedR4Fun t f)
    (hd : ∀ i, maskDegree4 (f i)+countTrue (canonR4 t i)=4) :
    makeR4 f∈rowsR4 t := by
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  rw [Main7A2.Collab.canonR4_degree] at h0 h1 h2
  fin_cases t <;>
    simp [sortedR4Fun] at hs <;>
    simp at h0 h1 h2 <;>
    simp [rowsR4,makeR4,sortedR4,mem_masks4,hs] <;>
    omega

theorem makeW4_mem (t : Fin 3) (f : Fin 4 → Fin 16)
    (hs : sortedW4Fun t f)
    (hd : ∀ i, maskDegree4 (f i)+countTrue (canonW4 t i)=5) :
    makeW4 f∈rowsW4 t := by
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  have h3 := hd 3
  rw [Main7A2.Collab.canonW4_degree] at h0 h1 h2 h3
  fin_cases t <;>
    simp [sortedW4Fun] at hs <;>
    simp at h0 h1 h2 h3 <;>
    simp [rowsW4,makeW4,sortedW4,mem_masks4,hs] <;>
    omega

end Main7A2.Collab.OneTwoCertificates
#print axioms Main7A2.Collab.OneTwoCertificates.makeR4_mem
#print axioms Main7A2.Collab.OneTwoCertificates.makeW4_mem
