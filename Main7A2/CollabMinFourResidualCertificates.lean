import Main7A2.CollabOneTwoCertificateTransfer
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Main7A2.Collab.OneTwoCertificates
open Main7

/-- Nine degree-preserving isomorphism representatives found by external
enumeration. The first has order 8; the remaining eight have order 10.
Coverage of all critical graphs is NOT asserted by this file. -/
def residualCases : List (List Nat × List Nat) :=
[([232,212,184,112,224,192,128,0,0,0,0,0,0,0,0,0], [3681076,3068527,4194204,525819,5142942,1529437,1647086,0,0,0,0,0,0,0,0,0]),
 ([912,904,120,832,224,960,768,768,0,0,0,0,0,0,0,0], [180358318,89768245,583786,225180186,2773155,136825787,270945647,74942413,0,0,0,0,0,0,0,0]),
 ([912,904,120,832,224,960,640,256,512,0,0,0,0,0,0,0], [180358318,133415681,207515,63648109,3042067,90119134,246239357,34588806,201768035,0,0,0,0,0,0,0]),
 ([912,904,120,608,352,896,896,768,0,0,0,0,0,0,0,0], [180358318,88944016,161896,40689747,11966584,144943568,274239819,236356841,0,0,0,0,0,0,0,0]),
 ([912,904,120,608,352,704,384,768,512,0,0,0,0,0,0,0], [180358318,225651468,265482,242289712,11949777,85530823,32118177,155649627,40353607,0,0,0,0,0,0,0]),
 ([792,228,224,912,832,960,768,768,0,0,0,0,0,0,0,0], [178713976,2100924,3092488,112832594,208003432,148355389,253651244,74942413,0,0,0,0,0,0,0,0]),
 ([792,228,224,912,832,960,640,256,512,0,0,0,0,0,0,0], [178713976,2790011,2100875,112832594,224944888,133884562,246239357,34588806,40353607,0,0,0,0,0,0,0]),
 ([792,228,224,912,608,896,896,256,512,0,0,0,0,0,0,0], [178713976,2790011,2100875,112832594,201952912,133413966,269298561,34588806,40353607,0,0,0,0,0,0,0]),
 ([792,228,224,912,608,832,384,768,512,0,0,0,0,0,0,0], [178713976,2672411,1277332,112832594,202255438,144355323,38706521,253651244,40353607,0,0,0,0,0,0,0])]

def residualAdj (m : List Nat) (i j : Fin 16) : Bool :=
  (m[min i.val j.val]! / 2^(max i.val j.val))%2 == 1

def residualCaseOK (c : List Nat × List Nat) : Bool :=
  matrixOK c.2 && (List.finRange 16).all (fun i =>
    (List.finRange 16).all (fun j => !residualAdj c.1 i j || digit c.2 i j != 0))

theorem residualCases_ok : residualCases.all residualCaseOK=true := by decide

theorem residual_case_colour (c : List Nat × List Nat) (hc : c∈residualCases) :
    matrixOK c.2=true := by
  have hh := List.all_eq_true.mp residualCases_ok c hc
  unfold residualCaseOK at hh
  cases he : matrixOK c.2 <;> simp_all

theorem residual_case_edge (c : List Nat × List Nat) (hc : c∈residualCases)
    (i j : Fin 16) (h : residualAdj c.1 i j=true) : digit c.2 i j≠0 := by
  have hh := List.all_eq_true.mp residualCases_ok c hc
  simp only [residualCaseOK,residual_case_colour c hc,Bool.true_and] at hh
  have hi := List.all_eq_true.mp hh i (by simp)
  have hj := List.all_eq_true.mp hi j (by simp)
  simpa [h] using hj

/-- Any graph embedded as a subgraph of a listed representative has a
six-edge-colouring. No criticality or external density premise. -/
theorem residual_case_transfer {V : Type*} {G : SimpleGraph V}
    (c : List Nat × List Nat) (hc : c∈residualCases) (f : V ↪ Fin 16)
    (hf : ∀ x y, G.Adj x y → residualAdj c.1 (f x) (f y)=true) :
    HasKColouring G 6 :=
  colour_of_matrix c.2 (residual_case_colour c hc) f
    (fun x y h => residual_case_edge c hc (f x) (f y) (hf x y h))

end Main7A2.Collab.OneTwoCertificates
#print axioms Main7A2.Collab.OneTwoCertificates.residualCases_ok
#print axioms Main7A2.Collab.OneTwoCertificates.residual_case_transfer
