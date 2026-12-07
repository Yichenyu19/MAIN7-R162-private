import Main7A2.R85CCubicCore
open Main7 Finset Main7A2.EightFullTables
set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
namespace Main7A2.CubicTable
/-- Two owners and paired supports at 0..5, clean class 6..9,
cubic core at 10..13. Core is allowed to be complete. -/
def allowed (x y : Fin 14) : Bool :=
  let a := min x.val y.val
  let b := max x.val y.val
  (a<b) && (
    (a<2 && (b==2+2*a || b==3+2*a)) ||
    (2≤a && a<6 && (a==2 || a==4) && b==a+1) ||
    (2≤a && a<6 && 6≤b && b<10) ||
    (10≤a && b<14) ||
    (a==6 && (b==11 || b==13)) ||
    (a==7 && (b==11 || b==12)) ||
    ((a==8 || a==9) && (b==12 || b==13)))

def colour (x y : Fin 14) : Fin 6 :=
  match key x y with
  | 2 => 0
  | 3 => 1
  | 18 => 3
  | 19 => 2
  | 31 => 2
  | 34 => 1
  | 35 => 3
  | 36 => 4
  | 37 => 5
  | 48 => 5
  | 49 => 0
  | 50 => 3
  | 51 => 4
  | 61 => 5
  | 62 => 0
  | 63 => 4
  | 64 => 1
  | 65 => 2
  | 76 => 4
  | 77 => 1
  | 78 => 0
  | 79 => 3
  | 95 => 2
  | 97 => 3
  | 109 => 5
  | 110 => 2
  | 124 => 5
  | 125 => 2
  | 138 => 0
  | 139 => 1
  | 151 => 4
  | 152 => 1
  | 153 => 5
  | 166 => 3
  | 167 => 0
  | 181 => 4
  | _ => 0

theorem allowed_symm (x y : Fin 14) : allowed x y=allowed y x := by
  unfold allowed
  rw [min_comm,max_comm]
theorem colour_symm (x y : Fin 14) : colour x y=colour y x := by
  have h : key x y=key y x := by unfold key; rw [min_comm,max_comm]
  unfold colour
  rw [h]
theorem table_proper : ∀ x y z : Fin 14, allowed x y=true → allowed x z=true →
    y≠z → colour x y≠colour x z := by decide
theorem owner_support : ∀ (a i : Fin 2), allowed (ownerLabel a) (supportLabel a i)=true := by decide
theorem support_pair : ∀ (a i j : Fin 2), i≠j → allowed (supportLabel a i) (supportLabel a j)=true := by decide
theorem support_clean : ∀ (a i : Fin 2) (j : Fin 4), allowed (supportLabel a i) (cleanLabel j)=true := by decide
theorem core_complete : ∀ (i j : Fin 4), i≠j → allowed (fiveLabel i) (fiveLabel j)=true := by decide
theorem colour_of_labels {V : Type*} {G : SimpleGraph V} (f : V ↪ Fin 14)
    (hf : ∀ x y, G.Adj x y → allowed (f x) (f y)=true) : HasKColouring G 6 := by
  refine ⟨⟨fun {x y} _ => colour (f x) (f y),?_,?_⟩⟩
  · intro x y _
    exact colour_symm _ _
  · intro x y z e e' hne
    exact table_proper (f x) (f y) (f z) (hf x y e) (hf x z e') (fun h => hne (f.injective h))

def cubicWitness (a b c d : Fin 6) : Nat :=
  match 216*a.val+36*b.val+6*c.val+d.val with
  | 9 => 27960
  | 16 => 77112
  | 19 => 31032
  | 26 => 80184
  | 39 => 28104
  | 45 => 40416
  | 54 => 28488
  | 55 => 40800
  | 57 => 46992
  | 76 => 77256
  | 88 => 138720
  | 96 => 77640
  | 98 => 139104
  | 100 => 145296
  | 109 => 31176
  | 114 => 31560
  | 115 => 40848
  | 117 => 46944
  | 127 => 46560
  | 146 => 80328
  | 156 => 80712
  | 158 => 139152
  | 160 => 145248
  | 170 => 144864
  | 219 => 28128
  | 225 => 40392
  | 234 => 28512
  | 235 => 40776
  | 237 => 59280
  | 255 => 40248
  | 269 => 101688
  | 270 => 55608
  | 284 => 117048
  | 299 => 101832
  | 305 => 151008
  | 319 => 102216
  | 320 => 151392
  | 323 => 182160
  | 324 => 28560
  | 325 => 56136
  | 327 => 59232
  | 330 => 55752
  | 342 => 58848
  | 404 => 117192
  | 409 => 117576
  | 410 => 151440
  | 413 => 182112
  | 428 => 181728
  | 436 => 77280
  | 448 => 138696
  | 456 => 77664
  | 458 => 139080
  | 460 => 206736
  | 479 => 101856
  | 485 => 150984
  | 499 => 102240
  | 500 => 151368
  | 503 => 231312
  | 508 => 138552
  | 515 => 150840
  | 528 => 203064
  | 535 => 215352
  | 576 => 77712
  | 578 => 203592
  | 580 => 206688
  | 588 => 203208
  | 600 => 206304
  | 619 => 102288
  | 620 => 215880
  | 623 => 231264
  | 625 => 215496
  | 643 => 230880
  | 649 => 31200
  | 654 => 31584
  | 655 => 56208
  | 657 => 46920
  | 667 => 46536
  | 684 => 31632
  | 685 => 56160
  | 687 => 59208
  | 690 => 55776
  | 702 => 58824
  | 757 => 46392
  | 762 => 58680
  | 785 => 110904
  | 790 => 123192
  | 815 => 111048
  | 821 => 160224
  | 825 => 111432
  | 826 => 160608
  | 827 => 185232
  | 850 => 123336
  | 855 => 123720
  | 856 => 160656
  | 857 => 185184
  | 862 => 184800
  | 866 => 80352
  | 876 => 80736
  | 878 => 203664
  | 880 => 145224
  | 890 => 144840
  | 936 => 80784
  | 938 => 203616
  | 940 => 206664
  | 948 => 203232
  | 960 => 206280
  | 995 => 111072
  | 1001 => 160200
  | 1005 => 111456
  | 1006 => 160584
  | 1007 => 234384
  | 1010 => 144696
  | 1020 => 206136
  | 1031 => 160056
  | 1041 => 221496
  | 1065 => 111504
  | 1066 => 222024
  | 1067 => 234336
  | 1071 => 221640
  | 1077 => 233952
  | 1124 => 117216
  | 1129 => 117600
  | 1130 => 215952
  | 1133 => 182088
  | 1148 => 181704
  | 1159 => 117648
  | 1160 => 215904
  | 1163 => 231240
  | 1165 => 215520
  | 1183 => 230856
  | 1210 => 123360
  | 1215 => 123744
  | 1216 => 222096
  | 1217 => 185160
  | 1222 => 184776
  | 1245 => 123792
  | 1246 => 222048
  | 1247 => 234312
  | 1251 => 221664
  | 1257 => 233928
  | 1268 => 181560
  | 1273 => 230712
  | 1282 => 184632
  | 1287 => 233784
  | _ => 0

theorem matrix_classification : ∀ a b c d : Fin 6,
    (∃ i j : Fin 4, i≠j ∧ colCount a b c d i=0 ∧ colCount a b c d j=2 ∧
      ∀ k : Fin 4, k≠i → k≠j → colCount a b c d k=3) →
    let k := cubicWitness a b c d
    (∀ i j : Fin 4, permC k i=permC k j → i=j) ∧
    (∀ i j : Fin 4, permW k i=permW k j → i=j) ∧
    (∀ i j : Fin 4, rowBit (rowAt a b c d i) j=true →
      allowed (cleanLabel (permC k i)) (fiveLabel (permW k j))=true) := by decide

end Main7A2.CubicTable
#print axioms Main7A2.CubicTable.table_proper
#print axioms Main7A2.CubicTable.matrix_classification
#print axioms Main7A2.CubicTable.colour_of_labels
