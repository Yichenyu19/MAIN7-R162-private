import Main7A2.CollabMinFourResidualTenCode
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Main7A2.Collab.OneTwoCertificates
def residualPack5 (b0 b1 b2 b3 b4 : Bool) : Fin 32 :=
  ⟨((if b0 then 1 else 0)+(if b1 then 2 else 0)+(if b2 then 4 else 0)+(if b3 then 8 else 0)+(if b4 then 16 else 0))%32,Nat.mod_lt _ (by decide)⟩

theorem residualPack5_bits : ∀ b0 b1 b2 b3 b4 : Bool,
    (residualPack5 b0 b1 b2 b3 b4).val.testBit 0=b0 ∧
    (residualPack5 b0 b1 b2 b3 b4).val.testBit 1=b1 ∧
    (residualPack5 b0 b1 b2 b3 b4).val.testBit 2=b2 ∧
    (residualPack5 b0 b1 b2 b3 b4).val.testBit 3=b3 ∧
    (residualPack5 b0 b1 b2 b3 b4).val.testBit 4=b4 := by decide

def residualPack10 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : Fin 1024 :=
  ⟨((if b0 then 1 else 0)+(if b1 then 2 else 0)+(if b2 then 4 else 0)+(if b3 then 8 else 0)+(if b4 then 16 else 0)+(if b5 then 32 else 0)+(if b6 then 64 else 0)+(if b7 then 128 else 0)+(if b8 then 256 else 0)+(if b9 then 512 else 0))%1024,Nat.mod_lt _ (by decide)⟩

theorem residualPack10_bits : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    (residualPack10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).val.testBit 0=b0 ∧
    (residualPack10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).val.testBit 1=b1 ∧
    (residualPack10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).val.testBit 2=b2 ∧
    (residualPack10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).val.testBit 3=b3 ∧
    (residualPack10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).val.testBit 4=b4 ∧
    (residualPack10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).val.testBit 5=b5 ∧
    (residualPack10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).val.testBit 6=b6 ∧
    (residualPack10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).val.testBit 7=b7 ∧
    (residualPack10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).val.testBit 8=b8 ∧
    (residualPack10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).val.testBit 9=b9 := by decide

def residualEncode5 (a : Fin 5 → Fin 5 → Bool) : Fin 1024 :=
  residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)
theorem residualEncode5_exact (a : Fin 5 → Fin 5 → Bool)
    (hs : ∀ i j, a i j=a j i) (hd : ∀ i, a i i=false) (i j : Fin 5) :
    edge5 (residualEncode5 a) i j=a i j := by
  fin_cases i <;> fin_cases j
  · change false=a 0 0
    exact (hd _).symm
  · change (residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).val.testBit 0=a 0 1
    exact (residualPack10_bits (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).1
  · change (residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).val.testBit 1=a 0 2
    exact (residualPack10_bits (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).2.1
  · change (residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).val.testBit 2=a 0 3
    exact (residualPack10_bits (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).2.2.1
  · change (residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).val.testBit 3=a 0 4
    exact (residualPack10_bits (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).2.2.2.1
  · change (residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).val.testBit 0=a 1 0
    rw [hs (1:Fin 5) (0:Fin 5)]
    exact (residualPack10_bits (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).1
  · change false=a 1 1
    exact (hd _).symm
  · change (residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).val.testBit 4=a 1 2
    exact (residualPack10_bits (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).2.2.2.2.1
  · change (residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).val.testBit 5=a 1 3
    exact (residualPack10_bits (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).2.2.2.2.2.1
  · change (residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).val.testBit 6=a 1 4
    exact (residualPack10_bits (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).2.2.2.2.2.2.1
  · change (residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).val.testBit 1=a 2 0
    rw [hs (2:Fin 5) (0:Fin 5)]
    exact (residualPack10_bits (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).2.1
  · change (residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).val.testBit 4=a 2 1
    rw [hs (2:Fin 5) (1:Fin 5)]
    exact (residualPack10_bits (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).2.2.2.2.1
  · change false=a 2 2
    exact (hd _).symm
  · change (residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).val.testBit 7=a 2 3
    exact (residualPack10_bits (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).2.2.2.2.2.2.2.1
  · change (residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).val.testBit 8=a 2 4
    exact (residualPack10_bits (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).2.2.2.2.2.2.2.2.1
  · change (residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).val.testBit 2=a 3 0
    rw [hs (3:Fin 5) (0:Fin 5)]
    exact (residualPack10_bits (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).2.2.1
  · change (residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).val.testBit 5=a 3 1
    rw [hs (3:Fin 5) (1:Fin 5)]
    exact (residualPack10_bits (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).2.2.2.2.2.1
  · change (residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).val.testBit 7=a 3 2
    rw [hs (3:Fin 5) (2:Fin 5)]
    exact (residualPack10_bits (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).2.2.2.2.2.2.2.1
  · change false=a 3 3
    exact (hd _).symm
  · change (residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).val.testBit 9=a 3 4
    exact (residualPack10_bits (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).2.2.2.2.2.2.2.2.2
  · change (residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).val.testBit 3=a 4 0
    rw [hs (4:Fin 5) (0:Fin 5)]
    exact (residualPack10_bits (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).2.2.2.1
  · change (residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).val.testBit 6=a 4 1
    rw [hs (4:Fin 5) (1:Fin 5)]
    exact (residualPack10_bits (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).2.2.2.2.2.2.1
  · change (residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).val.testBit 8=a 4 2
    rw [hs (4:Fin 5) (2:Fin 5)]
    exact (residualPack10_bits (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).2.2.2.2.2.2.2.2.1
  · change (residualPack10 (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).val.testBit 9=a 4 3
    rw [hs (4:Fin 5) (3:Fin 5)]
    exact (residualPack10_bits (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)).2.2.2.2.2.2.2.2.2
  · change false=a 4 4
    exact (hd _).symm

def residualRowCode5 (a : Fin 5 → Bool) : Fin 32 :=
  residualPack5 (a 0) (a 1) (a 2) (a 3) (a 4)
theorem residualRowCode5_exact (a : Fin 5 → Bool) (i : Fin 5) :
    row5 (residualRowCode5 a) i=a i := by
  fin_cases i
  · exact (residualPack5_bits (a 0) (a 1) (a 2) (a 3) (a 4)).1
  · exact (residualPack5_bits (a 0) (a 1) (a 2) (a 3) (a 4)).2.1
  · exact (residualPack5_bits (a 0) (a 1) (a 2) (a 3) (a 4)).2.2.1
  · exact (residualPack5_bits (a 0) (a 1) (a 2) (a 3) (a 4)).2.2.2.1
  · exact (residualPack5_bits (a 0) (a 1) (a 2) (a 3) (a 4)).2.2.2.2

theorem countTrue5 (a : Fin 5 → Bool) :
    countTrue a=(if a 0 then 1 else 0)+(if a 1 then 1 else 0)+
      (if a 2 then 1 else 0)+(if a 3 then 1 else 0)+(if a 4 then 1 else 0) := by
  have h : List.finRange 5=[0,1,2,3,4] := by decide
  rw [countTrue,h]
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    cases h3 : a 3 <;> cases h4 : a 4 <;> simp [h0,h1,h2,h3,h4]

theorem tenAdj_LL (l : Fin 1024) (b c : Fin 32) (q : Fin 1024) (i j : Fin 5) :
    tenAdj l b c q (lowLabel10 i) (lowLabel10 j)=edge5 l i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem tenAdj_QQ (l : Fin 1024) (b c : Fin 32) (q : Fin 1024) (i j : Fin 5) :
    tenAdj l b c q (fullLabel10 i) (fullLabel10 j)=edge5 q i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem tenAdj_LQ (l : Fin 1024) (b c : Fin 32) (q : Fin 1024) (i j : Fin 5) :
    tenAdj l b c q (lowLabel10 i) (fullLabel10 j)=cross10 b c i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem tenAdj_QL (l : Fin 1024) (b c : Fin 32) (q : Fin 1024) (i j : Fin 5) :
    tenAdj l b c q (fullLabel10 i) (lowLabel10 j)=cross10 b c j i := by
  fin_cases i <;> fin_cases j <;> rfl

end Main7A2.Collab.OneTwoCertificates
#print axioms Main7A2.Collab.OneTwoCertificates.residualEncode5_exact
#print axioms Main7A2.Collab.OneTwoCertificates.residualRowCode5_exact
