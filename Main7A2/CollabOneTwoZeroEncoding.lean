import Main7A2.CollabOneTwoZeroCheck
set_option maxHeartbeats 4000000
namespace Main7A2.Collab.OneTwoCertificates
def pack3 (b0 b1 b2 : Bool) : Fin 8 :=
  ⟨(if b0 then 1 else 0)+(if b1 then 2 else 0)+(if b2 then 4 else 0),by cases b0 <;> cases b1 <;> cases b2 <;> decide⟩

theorem pack3_bits : ∀ b0 b1 b2 : Bool, (pack3 b0 b1 b2).val.testBit 0=b0 ∧ (pack3 b0 b1 b2).val.testBit 1=b1 ∧ (pack3 b0 b1 b2).val.testBit 2=b2 := by decide

def pack4 (b0 b1 b2 b3 : Bool) : Fin 16 :=
  ⟨(if b0 then 1 else 0)+(if b1 then 2 else 0)+(if b2 then 4 else 0)+(if b3 then 8 else 0),by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide⟩

theorem pack4_bits : ∀ b0 b1 b2 b3 : Bool, (pack4 b0 b1 b2 b3).val.testBit 0=b0 ∧ (pack4 b0 b1 b2 b3).val.testBit 1=b1 ∧ (pack4 b0 b1 b2 b3).val.testBit 2=b2 ∧ (pack4 b0 b1 b2 b3).val.testBit 3=b3 := by decide

def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Fin 64 :=
  ⟨(if b0 then 1 else 0)+(if b1 then 2 else 0)+(if b2 then 4 else 0)+(if b3 then 8 else 0)+(if b4 then 16 else 0)+(if b5 then 32 else 0),by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide⟩

theorem pack6_bits : ∀ b0 b1 b2 b3 b4 b5 : Bool, (pack6 b0 b1 b2 b3 b4 b5).val.testBit 0=b0 ∧ (pack6 b0 b1 b2 b3 b4 b5).val.testBit 1=b1 ∧ (pack6 b0 b1 b2 b3 b4 b5).val.testBit 2=b2 ∧ (pack6 b0 b1 b2 b3 b4 b5).val.testBit 3=b3 ∧ (pack6 b0 b1 b2 b3 b4 b5).val.testBit 4=b4 ∧ (pack6 b0 b1 b2 b3 b4 b5).val.testBit 5=b5 := by decide

def rrCode (a : Fin 7 → Fin 7 → Bool) : Fin 8 := pack3 (a (ri 0) (ri 1)) (a (ri 0) (ri 2)) (a (ri 1) (ri 2))
theorem rrCode_exact (a : Fin 7 → Fin 7 → Bool) (hs : ∀ i j, a i j=a j i)
    (hd : ∀ i, a i i=false) (i j : Fin 3) :
    rrBit (rrCode a) i j=a (ri i) (ri j) := by
  fin_cases i <;> fin_cases j
  · change false=a (ri 0) (ri 0)
    exact (hd _).symm
  · change (pack3 (a (ri 0) (ri 1)) (a (ri 0) (ri 2)) (a (ri 1) (ri 2))).val.testBit 0=a (ri 0) (ri 1)
    exact (pack3_bits (a (ri 0) (ri 1)) (a (ri 0) (ri 2)) (a (ri 1) (ri 2))).1
  · change (pack3 (a (ri 0) (ri 1)) (a (ri 0) (ri 2)) (a (ri 1) (ri 2))).val.testBit 1=a (ri 0) (ri 2)
    exact (pack3_bits (a (ri 0) (ri 1)) (a (ri 0) (ri 2)) (a (ri 1) (ri 2))).2.1
  · change (pack3 (a (ri 0) (ri 1)) (a (ri 0) (ri 2)) (a (ri 1) (ri 2))).val.testBit 0=a (ri 1) (ri 0)
    rw [hs (ri 1) (ri 0)]
    exact (pack3_bits (a (ri 0) (ri 1)) (a (ri 0) (ri 2)) (a (ri 1) (ri 2))).1
  · change false=a (ri 1) (ri 1)
    exact (hd _).symm
  · change (pack3 (a (ri 0) (ri 1)) (a (ri 0) (ri 2)) (a (ri 1) (ri 2))).val.testBit 2=a (ri 1) (ri 2)
    exact (pack3_bits (a (ri 0) (ri 1)) (a (ri 0) (ri 2)) (a (ri 1) (ri 2))).2.2
  · change (pack3 (a (ri 0) (ri 1)) (a (ri 0) (ri 2)) (a (ri 1) (ri 2))).val.testBit 1=a (ri 2) (ri 0)
    rw [hs (ri 2) (ri 0)]
    exact (pack3_bits (a (ri 0) (ri 1)) (a (ri 0) (ri 2)) (a (ri 1) (ri 2))).2.1
  · change (pack3 (a (ri 0) (ri 1)) (a (ri 0) (ri 2)) (a (ri 1) (ri 2))).val.testBit 2=a (ri 2) (ri 1)
    rw [hs (ri 2) (ri 1)]
    exact (pack3_bits (a (ri 0) (ri 1)) (a (ri 0) (ri 2)) (a (ri 1) (ri 2))).2.2
  · change false=a (ri 2) (ri 2)
    exact (hd _).symm


def ccCode (a : Fin 7 → Fin 7 → Bool) : Fin 64 := pack6 (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))
theorem ccCode_exact (a : Fin 7 → Fin 7 → Bool) (hs : ∀ i j, a i j=a j i)
    (hd : ∀ i, a i i=false) (i j : Fin 4) :
    ccBit (ccCode a) i j=a (ci i) (ci j) := by
  fin_cases i <;> fin_cases j
  · change false=a (ci 0) (ci 0)
    exact (hd _).symm
  · change (pack6 (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).val.testBit 0=a (ci 0) (ci 1)
    exact (pack6_bits (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).1
  · change (pack6 (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).val.testBit 1=a (ci 0) (ci 2)
    exact (pack6_bits (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).2.1
  · change (pack6 (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).val.testBit 2=a (ci 0) (ci 3)
    exact (pack6_bits (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).2.2.1
  · change (pack6 (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).val.testBit 0=a (ci 1) (ci 0)
    rw [hs (ci 1) (ci 0)]
    exact (pack6_bits (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).1
  · change false=a (ci 1) (ci 1)
    exact (hd _).symm
  · change (pack6 (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).val.testBit 3=a (ci 1) (ci 2)
    exact (pack6_bits (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).2.2.2.1
  · change (pack6 (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).val.testBit 4=a (ci 1) (ci 3)
    exact (pack6_bits (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).2.2.2.2.1
  · change (pack6 (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).val.testBit 1=a (ci 2) (ci 0)
    rw [hs (ci 2) (ci 0)]
    exact (pack6_bits (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).2.1
  · change (pack6 (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).val.testBit 3=a (ci 2) (ci 1)
    rw [hs (ci 2) (ci 1)]
    exact (pack6_bits (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).2.2.2.1
  · change false=a (ci 2) (ci 2)
    exact (hd _).symm
  · change (pack6 (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).val.testBit 5=a (ci 2) (ci 3)
    exact (pack6_bits (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).2.2.2.2.2
  · change (pack6 (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).val.testBit 2=a (ci 3) (ci 0)
    rw [hs (ci 3) (ci 0)]
    exact (pack6_bits (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).2.2.1
  · change (pack6 (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).val.testBit 4=a (ci 3) (ci 1)
    rw [hs (ci 3) (ci 1)]
    exact (pack6_bits (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).2.2.2.2.1
  · change (pack6 (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).val.testBit 5=a (ci 3) (ci 2)
    rw [hs (ci 3) (ci 2)]
    exact (pack6_bits (a (ci 0) (ci 1)) (a (ci 0) (ci 2)) (a (ci 0) (ci 3)) (a (ci 1) (ci 2)) (a (ci 1) (ci 3)) (a (ci 2) (ci 3))).2.2.2.2.2
  · change false=a (ci 3) (ci 3)
    exact (hd _).symm


def rcCode (a : Fin 7 → Fin 7 → Bool) (i : Fin 3) : Fin 16 :=
  pack4 (a (ri i) (ci 0)) (a (ri i) (ci 1)) (a (ri i) (ci 2)) (a (ri i) (ci 3))

theorem rcCode_exact (a : Fin 7 → Fin 7 → Bool) (i : Fin 3) (j : Fin 4) :
    rcBit (rcCode a 0) (rcCode a 1) (rcCode a 2) i j=a (ri i) (ci j) := by
  fin_cases i <;> fin_cases j
  · change (pack4 (a (ri 0) (ci 0)) (a (ri 0) (ci 1)) (a (ri 0) (ci 2)) (a (ri 0) (ci 3))).val.testBit 0=a (ri 0) (ci 0)
    exact (pack4_bits (a (ri 0) (ci 0)) (a (ri 0) (ci 1)) (a (ri 0) (ci 2)) (a (ri 0) (ci 3))).1
  · change (pack4 (a (ri 0) (ci 0)) (a (ri 0) (ci 1)) (a (ri 0) (ci 2)) (a (ri 0) (ci 3))).val.testBit 1=a (ri 0) (ci 1)
    exact (pack4_bits (a (ri 0) (ci 0)) (a (ri 0) (ci 1)) (a (ri 0) (ci 2)) (a (ri 0) (ci 3))).2.1
  · change (pack4 (a (ri 0) (ci 0)) (a (ri 0) (ci 1)) (a (ri 0) (ci 2)) (a (ri 0) (ci 3))).val.testBit 2=a (ri 0) (ci 2)
    exact (pack4_bits (a (ri 0) (ci 0)) (a (ri 0) (ci 1)) (a (ri 0) (ci 2)) (a (ri 0) (ci 3))).2.2.1
  · change (pack4 (a (ri 0) (ci 0)) (a (ri 0) (ci 1)) (a (ri 0) (ci 2)) (a (ri 0) (ci 3))).val.testBit 3=a (ri 0) (ci 3)
    exact (pack4_bits (a (ri 0) (ci 0)) (a (ri 0) (ci 1)) (a (ri 0) (ci 2)) (a (ri 0) (ci 3))).2.2.2
  · change (pack4 (a (ri 1) (ci 0)) (a (ri 1) (ci 1)) (a (ri 1) (ci 2)) (a (ri 1) (ci 3))).val.testBit 0=a (ri 1) (ci 0)
    exact (pack4_bits (a (ri 1) (ci 0)) (a (ri 1) (ci 1)) (a (ri 1) (ci 2)) (a (ri 1) (ci 3))).1
  · change (pack4 (a (ri 1) (ci 0)) (a (ri 1) (ci 1)) (a (ri 1) (ci 2)) (a (ri 1) (ci 3))).val.testBit 1=a (ri 1) (ci 1)
    exact (pack4_bits (a (ri 1) (ci 0)) (a (ri 1) (ci 1)) (a (ri 1) (ci 2)) (a (ri 1) (ci 3))).2.1
  · change (pack4 (a (ri 1) (ci 0)) (a (ri 1) (ci 1)) (a (ri 1) (ci 2)) (a (ri 1) (ci 3))).val.testBit 2=a (ri 1) (ci 2)
    exact (pack4_bits (a (ri 1) (ci 0)) (a (ri 1) (ci 1)) (a (ri 1) (ci 2)) (a (ri 1) (ci 3))).2.2.1
  · change (pack4 (a (ri 1) (ci 0)) (a (ri 1) (ci 1)) (a (ri 1) (ci 2)) (a (ri 1) (ci 3))).val.testBit 3=a (ri 1) (ci 3)
    exact (pack4_bits (a (ri 1) (ci 0)) (a (ri 1) (ci 1)) (a (ri 1) (ci 2)) (a (ri 1) (ci 3))).2.2.2
  · change (pack4 (a (ri 2) (ci 0)) (a (ri 2) (ci 1)) (a (ri 2) (ci 2)) (a (ri 2) (ci 3))).val.testBit 0=a (ri 2) (ci 0)
    exact (pack4_bits (a (ri 2) (ci 0)) (a (ri 2) (ci 1)) (a (ri 2) (ci 2)) (a (ri 2) (ci 3))).1
  · change (pack4 (a (ri 2) (ci 0)) (a (ri 2) (ci 1)) (a (ri 2) (ci 2)) (a (ri 2) (ci 3))).val.testBit 1=a (ri 2) (ci 1)
    exact (pack4_bits (a (ri 2) (ci 0)) (a (ri 2) (ci 1)) (a (ri 2) (ci 2)) (a (ri 2) (ci 3))).2.1
  · change (pack4 (a (ri 2) (ci 0)) (a (ri 2) (ci 1)) (a (ri 2) (ci 2)) (a (ri 2) (ci 3))).val.testBit 2=a (ri 2) (ci 2)
    exact (pack4_bits (a (ri 2) (ci 0)) (a (ri 2) (ci 1)) (a (ri 2) (ci 2)) (a (ri 2) (ci 3))).2.2.1
  · change (pack4 (a (ri 2) (ci 0)) (a (ri 2) (ci 1)) (a (ri 2) (ci 2)) (a (ri 2) (ci 3))).val.testBit 3=a (ri 2) (ci 3)
    exact (pack4_bits (a (ri 2) (ci 0)) (a (ri 2) (ci 1)) (a (ri 2) (ci 2)) (a (ri 2) (ci 3))).2.2.2

theorem encode0_exact (a : Fin 7 → Fin 7 → Bool) (hs : ∀ i j, a i j=a j i)
    (hd : ∀ i, a i i=false) (i j : Fin 7) :
    residualAdj0 (rrCode a) (rcCode a 0) (rcCode a 1) (rcCode a 2) (ccCode a) i j=a i j := by
  unfold residualAdj0
  split
  · rename_i hi
    split
    · rename_i hj
      exact rrCode_exact a hs hd ⟨i.val,hi⟩ ⟨j.val,hj⟩
    · rename_i hj
      have he : ci ⟨j.val-3,by omega⟩=j := Fin.ext (by simp [ci]; omega)
      have hri : ri ⟨i.val,hi⟩=i := Fin.ext rfl
      simpa only [he,hri] using rcCode_exact a ⟨i.val,hi⟩ ⟨j.val-3,by omega⟩
  · rename_i hi
    split
    · rename_i hj
      have he : ci ⟨i.val-3,by omega⟩=i := Fin.ext (by simp [ci]; omega)
      rw [hs i j]
      have hrj : ri ⟨j.val,hj⟩=j := Fin.ext rfl
      simpa only [he,hrj] using rcCode_exact a ⟨j.val,hj⟩ ⟨i.val-3,by omega⟩
    · rename_i hj
      have he : ci ⟨i.val-3,by omega⟩=i := Fin.ext (by simp [ci]; omega)
      have he' : ci ⟨j.val-3,by omega⟩=j := Fin.ext (by simp [ci]; omega)
      simpa only [he,he'] using ccCode_exact a hs hd ⟨i.val-3,by omega⟩ ⟨j.val-3,by omega⟩

theorem countTrue_split7 (f : Fin 7 → Bool) :
    countTrue f=countTrue (fun i : Fin 3 => f (ri i))+countTrue (fun j : Fin 4 => f (ci j)) := by
  have he : List.finRange 7=(List.finRange 3).map ri ++ (List.finRange 4).map ci := by decide
  unfold countTrue
  rw [he,List.filter_append,List.length_append]
  simp [List.filter_map,Function.comp_def]

theorem encode0_row (a : Fin 7 → Fin 7 → Bool) (hs : ∀ i j, a i j=a j i)
    (hd : ∀ i, a i i=false) (hdeg : ∀ i, countTrue (a i)=4) (i : Fin 3) :
    rcCode a i ∈ rowChoices (rrCode a) i := by
  have h := hdeg (ri i)
  rw [countTrue_split7] at h
  have he : ∀ j : Fin 4, (rcCode a i).val.testBit j.val=a (ri i) (ci j) := by
    intro j
    have h := rcCode_exact a i j
    fin_cases i <;> exact h
  unfold rowChoices
  apply List.mem_filter.mpr
  refine ⟨by simp,?_⟩
  simp only [beq_iff_eq]
  rw [show rrBit (rrCode a) i=(fun j => a (ri i) (ri j)) from funext (rrCode_exact a hs hd i)]
  rw [show (fun j : Fin 4 => (rcCode a i).val.testBit j.val)=(fun j => a (ri i) (ci j)) from funext he]
  exact h

theorem encode0_clean (a : Fin 7 → Fin 7 → Bool) (hs : ∀ i j, a i j=a j i)
    (hd : ∀ i, a i i=false) (hdeg : ∀ i, countTrue (a i)=4) :
    cleanValid (rcCode a 0) (rcCode a 1) (rcCode a 2) (ccCode a)=true := by
  unfold cleanValid
  apply List.all_eq_true.mpr
  intro j _
  simp only [beq_iff_eq]
  have h := hdeg (ci j)
  rw [countTrue_split7] at h
  rw [show (fun i => rcBit (rcCode a 0) (rcCode a 1) (rcCode a 2) i j)=(fun i => a (ci j) (ri i)) from
    funext (fun i => (rcCode_exact a i j).trans (hs _ _))]
  rw [show ccBit (ccCode a) j=(fun i => a (ci j) (ci i)) from funext (ccCode_exact a hs hd j)]
  exact h

end Main7A2.Collab.OneTwoCertificates
#print axioms Main7A2.Collab.OneTwoCertificates.encode0_exact
#print axioms Main7A2.Collab.OneTwoCertificates.encode0_row
#print axioms Main7A2.Collab.OneTwoCertificates.encode0_clean
