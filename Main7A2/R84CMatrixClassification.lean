import Main7A2.R84CEightResidualRows
open Main7 Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
namespace Main7A2.EightFullTables

/-- The six unordered two-subsets of Fin 4. -/
def rowBit (r : Fin 6) (j : Fin 4) : Bool :=
  match r.val with
  | 0 => j.val == 0 || j.val == 1
  | 1 => j.val == 0 || j.val == 2
  | 2 => j.val == 0 || j.val == 3
  | 3 => j.val == 1 || j.val == 2
  | 4 => j.val == 1 || j.val == 3
  | _ => j.val == 2 || j.val == 3

theorem rowBit_exhaustive : ∀ s : Finset (Fin 4), s.card=2 →
    ∃ r : Fin 6, ∀ j, j∈s ↔ rowBit r j=true := by decide

def rowAt (a b c d : Fin 6) (i : Fin 4) : Fin 6 :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def colCount (a b c d : Fin 6) (j : Fin 4) : Nat :=
  (if rowBit a j then 1 else 0)+(if rowBit b j then 1 else 0)+
    (if rowBit c j then 1 else 0)+(if rowBit d j then 1 else 0)

def certificate (k : Nat) : Nat :=
  match k with
  | 35 => 234387
  | 65 => 231122
  | 70 => 231314
  | 95 => 181970
  | 105 => 182162
  | 125 => 234194
  | 140 => 234386
  | 155 => 185042
  | 175 => 185234
  | 185 => 234339
  | 190 => 231266
  | 195 => 182114
  | 200 => 234338
  | 205 => 185186
  | 210 => 233955
  | 245 => 206738
  | 250 => 206546
  | 280 => 222099
  | 310 => 145106
  | 315 => 145298
  | 340 => 221906
  | 350 => 222098
  | 365 => 206690
  | 370 => 222051
  | 375 => 145250
  | 380 => 222050
  | 385 => 221667
  | 390 => 160610
  | 400 => 160466
  | 420 => 160658
  | 455 => 59282
  | 465 => 59090
  | 490 => 46994
  | 495 => 46802
  | 525 => 123795
  | 545 => 59234
  | 550 => 46946
  | 555 => 123747
  | 560 => 123363
  | 565 => 123746
  | 570 => 111458
  | 585 => 123602
  | 595 => 123794
  | 615 => 111314
  | 630 => 111506
  | 665 => 203666
  | 680 => 203474
  | 700 => 215954
  | 710 => 215762
  | 725 => 203618
  | 730 => 215906
  | 735 => 215523
  | 740 => 215907
  | 745 => 139106
  | 750 => 151394
  | 770 => 215955
  | 800 => 138962
  | 805 => 139154
  | 830 => 151250
  | 840 => 151442
  | 875 => 56210
  | 895 => 56018
  | 905 => 56162
  | 910 => 117219
  | 915 => 117602
  | 920 => 40802
  | 925 => 117603
  | 930 => 102242
  | 945 => 117650
  | 955 => 117458
  | 980 => 40850
  | 985 => 40658
  | 1015 => 117651
  | 1045 => 102098
  | 1050 => 102290
  | 1085 => 80355
  | 1090 => 31586
  | 1095 => 80738
  | 1100 => 28514
  | 1105 => 77666
  | 1110 => 80739
  | 1120 => 31634
  | 1140 => 31442
  | 1155 => 80786
  | 1170 => 80594
  | 1190 => 28562
  | 1200 => 28370
  | 1225 => 77714
  | 1230 => 77522
  | 1260 => 80787
  | _ => 0

def witness (a b c d : Fin 6) : Nat :=
  certificate (216*a.val+36*b.val+6*c.val+d.val)

def tableType (k : Nat) : Fin 4 := ⟨k%4,Nat.mod_lt _ (by decide)⟩
def permC (k : Nat) (i : Fin 4) : Fin 4 :=
  ⟨(k/4/4^i.val)%4,Nat.mod_lt _ (by decide)⟩
def permW (k : Nat) (i : Fin 4) : Fin 4 :=
  ⟨(k/1024/4^i.val)%4,Nat.mod_lt _ (by decide)⟩

def cleanLabel (i : Fin 4) : Fin 14 := ⟨6+i.val,by omega⟩
def fiveLabel (i : Fin 4) : Fin 14 := ⟨10+i.val,by omega⟩

/-- Exhaustion of the finite row-code space, with explicit relabeling
witnesses. This is a kernel-decided certificate, not an axiom. -/
theorem matrix_classification : ∀ a b c d : Fin 6,
    (∀ j : Fin 4, colCount a b c d j=2) →
    let k := witness a b c d
    (tableType k=2 ∨ tableType k=3) ∧
    (∀ i j : Fin 4, permC k i=permC k j → i=j) ∧
    (∀ i j : Fin 4, permW k i=permW k j → i=j) ∧
    (∀ i j : Fin 4, rowBit (rowAt a b c d i) j=true →
      allowed (tableType k) (cleanLabel (permC k i)) (fiveLabel (permW k j))=true) := by decide

end Main7A2.EightFullTables
#print axioms Main7A2.EightFullTables.rowBit_exhaustive
#print axioms Main7A2.EightFullTables.matrix_classification
