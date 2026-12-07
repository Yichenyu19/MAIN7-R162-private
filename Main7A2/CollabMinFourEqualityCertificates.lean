import Main7A2.CollabMinFourEqualityCore
import Main7A2.CollabOneTwoCertificates
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Main7A2.Collab.OneTwoCertificates

/-- A core of six vertices, with one missing partner per vertex, and
two adjacent quartic pairs attached to the two triples of core vertices. -/
def equalityAdj10 (p : List Nat) (i j : Fin 16) : Bool :=
  let a := min i.val j.val
  let b := max i.val j.val
  (a<6 && b<6 && a != b && p[a]! != b) ||
  (a<3 && b>=6 && b<8) ||
  (a>=3 && a<6 && b>=8 && b<10) ||
  (a==6 && b==7) || (a==8 && b==9)

def equalityCases10 : List (List Nat × List Nat) :=
[  ([1,0,3,2,5,4], [5604669,3685143,4643534,126936068,236356841,69177612,823543,0,80707214,0,0,0,0,0,0,0]),
  ([1,0,4,5,2,3], [5604669,3592533,4622954,270955251,51984051,207532836,823543,0,121060821,0,0,0,0,0,0,0]),
  ([1,0,5,4,3,2], [5604669,3264429,4603746,270962454,224860853,155649627,823543,0,40353607,0,0,0,0,0,0,0]),
  ([2,3,0,1,5,4], [5604627,4643828,3684849,126936068,236356841,69177612,823543,0,80707214,0,0,0,0,0,0,0]),
  ([2,4,0,5,1,3], [5604627,4623248,3592239,270955251,51984051,207532836,823543,0,121060821,0,0,0,0,0,0,0]),
  ([2,5,0,4,3,1], [5604627,4603844,3264331,270962454,224860853,155649627,823543,0,40353607,0,0,0,0,0,0,0]),
  ([3,2,1,0,5,4], [5604039,4645592,3680047,178744846,224827239,270945647,823543,0,40353607,0,0,0,0,0,0,0]),
  ([3,4,5,0,1,2], [5604039,4624130,3427942,178730440,63496846,155649627,1647086,0,80707214,0,0,0,0,0,0,0]),
  ([3,5,4,0,2,1], [5604039,3545738,4607176,178744846,103850453,155649627,823543,0,40353607,0,0,0,0,0,0,0]),
  ([4,2,1,5,0,3], [5597865,4653824,3677989,224829640,178742445,270945647,823543,0,40353607,0,0,0,0,0,0,0]),
  ([4,3,5,1,0,2], [5597865,4636478,3425884,224848848,167229650,270945647,1647086,0,80707214,0,0,0,0,0,0,0]),
  ([4,5,3,2,0,1], [5597865,3543680,4619524,224863254,172994451,270945647,823543,0,40353607,0,0,0,0,0,0,0]),
  ([5,2,1,4,3,0], [5540241,4697042,3735613,224844046,270979261,178708831,823543,0,40353607,0,0,0,0,0,0,0]),
  ([5,3,4,1,2,0], [5540241,4694102,3497914,224863254,270996068,167179229,1647086,0,80707214,0,0,0,0,0,0,0]),
  ([5,4,3,2,1,0], [5540241,3615710,4691554,224848848,270996068,172944030,823543,0,40353607,0,0,0,0,0,0,0])]

def equalityCaseOK (c : List Nat × List Nat) : Bool :=
  matrixOK c.2 && (List.finRange 16).all (fun i =>
    (List.finRange 16).all (fun j => !equalityAdj10 c.1 i j || digit c.2 i j != 0))

theorem equalityCases10_ok : equalityCases10.all equalityCaseOK=true := by decide

theorem equality_case_colour (c : List Nat × List Nat) (hc : c∈equalityCases10) :
    matrixOK c.2=true := by
  have hh := List.all_eq_true.mp equalityCases10_ok c hc
  unfold equalityCaseOK at hh
  cases he : matrixOK c.2 <;> simp_all

theorem equality_case_edge (c : List Nat × List Nat) (hc : c∈equalityCases10)
    (i j : Fin 16) (h : equalityAdj10 c.1 i j=true) : digit c.2 i j≠0 := by
  have hh := List.all_eq_true.mp equalityCases10_ok c hc
  simp only [equalityCaseOK,equality_case_colour c hc,Bool.true_and] at hh
  have hi := List.all_eq_true.mp hh i (by simp)
  have hj := List.all_eq_true.mp hi j (by simp)
  simpa [h] using hj

end Main7A2.Collab.OneTwoCertificates
#print axioms Main7A2.Collab.OneTwoCertificates.equalityCases10_ok
#print axioms Main7A2.Collab.OneTwoCertificates.equality_case_colour
#print axioms Main7A2.Collab.OneTwoCertificates.equality_case_edge
