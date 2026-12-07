import Main7A2.CollabOneTwoFourCovered
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Main7A2.Collab.OneTwoCertificates

def edgeCount3Code (r : Fin 8) : Nat :=
  (if r.val.testBit 0 then 1 else 0) +
  (if r.val.testBit 1 then 1 else 0) +
  (if r.val.testBit 2 then 1 else 0)

def edgeCount4Code (c : Fin 64) : Nat :=
  (if c.val.testBit 0 then 1 else 0) +
  (if c.val.testBit 1 then 1 else 0) +
  (if c.val.testBit 2 then 1 else 0) +
  (if c.val.testBit 3 then 1 else 0) +
  (if c.val.testBit 4 then 1 else 0) +
  (if c.val.testBit 5 then 1 else 0)

def canonR4 (t : Fin 3) (i j : Fin 3) : Bool :=
  if t.val=0 then
    (i.val==0 && j.val==1) || (i.val==1 && j.val==0) ||
    (i.val==1 && j.val==2) || (i.val==2 && j.val==1)
  else decide (i≠j)

def canonW4 (t : Fin 3) (i j : Fin 4) : Bool :=
  if t.val=1 then
    decide (i≠j) && !((i.val==0 && j.val==1) || (i.val==1 && j.val==0))
  else decide (i≠j)

def canonC4 (t : Fin 3) (i j : Fin 4) : Bool :=
  if t.val=2 then
    (i.val==0 && j.val==1) || (i.val==1 && j.val==0)
  else false

theorem canonical_R4 (t : Fin 3) (r : Fin 8)
    (h : edgeCount3Code r = if t.val=0 then 2 else 3) :
    ∃ e : Fin 3 ≃ Fin 3, ∀ i j, rrBit r (e i) (e j)=canonR4 t i j := by
  fin_cases t
  · have hx : edgeCount3Code r=2 := by simpa using h
    fin_cases r <;> norm_num [edgeCount3Code] at hx <;> first | contradiction | decide
  · have hx : edgeCount3Code r=3 := by simpa using h
    fin_cases r <;> norm_num [edgeCount3Code] at hx <;> first | contradiction | decide
  · have hx : edgeCount3Code r=3 := by simpa using h
    fin_cases r <;> norm_num [edgeCount3Code] at hx <;> first | contradiction | decide

theorem canonical_W4 (t : Fin 3) (w : Fin 64)
    (h : edgeCount4Code w = if t.val=1 then 5 else 6) :
    ∃ e : Fin 4 ≃ Fin 4, ∀ i j, ccBit w (e i) (e j)=canonW4 t i j := by
  fin_cases t
  · have hx : edgeCount4Code w=6 := by simpa using h
    fin_cases w <;> norm_num [edgeCount4Code] at hx <;> first | contradiction | decide
  · have hx : edgeCount4Code w=5 := by simpa using h
    fin_cases w <;> norm_num [edgeCount4Code] at hx <;> first | contradiction | decide
  · have hx : edgeCount4Code w=6 := by simpa using h
    fin_cases w <;> norm_num [edgeCount4Code] at hx <;> first | contradiction | decide

theorem canonical_C4 (t : Fin 3) (c : Fin 64)
    (h : edgeCount4Code c = if t.val=2 then 1 else 0) :
    ∃ e : Fin 4 ≃ Fin 4, ∀ i j, ccBit c (e i) (e j)=canonC4 t i j := by
  fin_cases t
  · have hx : edgeCount4Code c=0 := by simpa using h
    fin_cases c <;> norm_num [edgeCount4Code] at hx <;> first | contradiction | decide
  · have hx : edgeCount4Code c=0 := by simpa using h
    fin_cases c <;> norm_num [edgeCount4Code] at hx <;> first | contradiction | decide
  · have hx : edgeCount4Code c=1 := by simpa using h
    fin_cases c <;> norm_num [edgeCount4Code] at hx <;> first | contradiction | decide

end Main7A2.Collab.OneTwoCertificates
#print axioms Main7A2.Collab.OneTwoCertificates.canonical_R4
#print axioms Main7A2.Collab.OneTwoCertificates.canonical_W4
#print axioms Main7A2.Collab.OneTwoCertificates.canonical_C4

