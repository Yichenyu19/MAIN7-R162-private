import Main7A2.CollabMinFourResidualCertificates
import Main7A2.CollabOneTwoZeroCode
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Main7A2.Collab.OneTwoCertificates

/-- The only free edges after the analytic ten-vertex reduction:
a graph on each five-vertex layer and two quintic-to-full rows. -/
def edge5 (k : Fin 1024) (i j : Fin 5) : Bool :=
  if i=j then false else
    k.val.testBit (if min i.val j.val=0 then max i.val j.val-1
      else if min i.val j.val=1 then max i.val j.val+2
      else if min i.val j.val=2 then max i.val j.val+4 else 9)

def row5 (b : Fin 32) (i : Fin 5) : Bool := b.val.testBit i.val

def lowValid10 (l : Fin 1024) : Bool :=
  (List.finRange 5).all (fun i => countTrue (edge5 l i)==(if i.val<2 then 1 else 2)) &&
    !edge5 l 2 0 && !edge5 l 2 1

def coreValid10 (q : Fin 1024) : Bool :=
  (List.finRange 5).all (fun i => decide (3≤countTrue (edge5 q i)))

def rowValid10 (b : Fin 32) : Bool := countTrue (row5 b)==3

def lowChoices10 : List (Fin 1024) := [424,452,897]
def coreChoices10 : List (Fin 1024) := [495,509,510,511,735,763,766,767,831,887,894,895,955,957,959,983,989,991,999,1003,1007,1015,1019,1021,1022,1023]
def rowChoices10 : List (Fin 32) := [7,11,13,14,19,21,22,25,26,28]

theorem lowChoices10_cover : ∀ l : Fin 1024, lowValid10 l=true → l∈lowChoices10 := by decide
theorem coreChoices10_cover : ∀ q : Fin 1024, coreValid10 q=true → q∈coreChoices10 := by decide
theorem rowChoices10_cover : ∀ b : Fin 32, rowValid10 b=true → b∈rowChoices10 := by decide

def tenValid (b c : Fin 32) (q : Fin 1024) : Bool :=
  (List.finRange 5).all (fun i =>
    countTrue (edge5 q i)+(if i.val<2 then 1 else 2)+
      (if row5 b i then 1 else 0)+(if row5 c i then 1 else 0)==6)

def cross10 (b c : Fin 32) (i j : Fin 5) : Bool :=
  if i.val<2 then decide (2≤j.val)
  else if i.val=2 then decide (j.val<2)
  else if i.val=3 then row5 b j else row5 c j

def lowLabel10 (i : Fin 5) : Fin 10 := ⟨i.val,by omega⟩
def fullLabel10 (i : Fin 5) : Fin 10 := ⟨5+i.val,by omega⟩

def tenAdj (l : Fin 1024) (b c : Fin 32) (q : Fin 1024)
    (i j : Fin 10) : Bool :=
  if hi : i.val<5 then
    if hj : j.val<5 then edge5 l ⟨i.val,hi⟩ ⟨j.val,hj⟩
    else cross10 b c ⟨i.val,hi⟩ ⟨j.val-5,by omega⟩
  else
    if hj : j.val<5 then cross10 b c ⟨j.val,hj⟩ ⟨i.val-5,by omega⟩
    else edge5 q ⟨i.val-5,by omega⟩ ⟨j.val-5,by omega⟩

def tenKey (l : Fin 1024) (b c : Fin 32) (q : Fin 1024) : Nat :=
  l.val+1024*(b.val+32*(c.val+32*q.val))

/-- Untrusted relabellings into the existing eight ten-vertex colour
certificates. The exhaustive checker below verifies them, including
coverage. No native decision or external enumeration is a premise. -/
def tenWitness (k : Nat) : Nat :=
  if k < 803839400 then
    if k < 535408068 then
      if k < 533981057 then
        if k < 519682500 then
          if k < 519428993 then
            if k < 519302017 then
              if k < 519301572 then
                if k = 519301544 then 5893382324881 else 0
              else
                if k = 519301572 then 5893382324746 else 0
            else
              if k < 519428520 then
                if k = 519302017 then 3922473074992 else 0
              else
                if k < 519428548 then
                  if k = 519428520 then 5857143538322 else 0
                else
                  if k = 519428548 then 5857143538187 else 0
          else
            if k < 519523780 then
              if k < 519523752 then
                if k = 519428993 then 3378891276593 else 0
              else
                if k = 519523752 then 4697501815307 else 0
            else
              if k < 519524225 then
                if k = 519523780 then 4697501815442 else 0
              else
                if k < 519682472 then
                  if k = 519524225 then 4538532999473 else 0
                else
                  if k = 519682472 then 4697502368402 else 0
        else
          if k < 519904680 then
            if k < 519777704 then
              if k < 519682945 then
                if k = 519682500 then 4697502368267 else 0
              else
                if k = 519682945 then 4538532446513 else 0
            else
              if k < 519777732 then
                if k = 519777704 then 5857142985227 else 0
              else
                if k < 519778177 then
                  if k = 519777732 then 5857142985362 else 0
                else
                  if k = 519778177 then 3378891829553 else 0
          else
            if k < 519905153 then
              if k < 519904708 then
                if k = 519904680 then 5893381771786 else 0
              else
                if k = 519904708 then 5893381771921 else 0
            else
              if k < 533980584 then
                if k = 519905153 then 3922473627952 else 0
              else
                if k < 533980612 then
                  if k = 533980584 then 5893240767121 else 0
                else
                  if k = 533980612 then 5893240766986 else 0
      else
        if k < 534425000 then
          if k < 534171076 then
            if k < 534107588 then
              if k < 534107560 then
                if k = 533981057 then 3922331517232 else 0
              else
                if k = 534107560 then 5857001980562 else 0
            else
              if k < 534108033 then
                if k = 534107588 then 5857001980427 else 0
              else
                if k < 534171048 then
                  if k = 534108033 then 3378749718833 else 0
                else
                  if k = 534171048 then 4697360257547 else 0
          else
            if k < 534361512 then
              if k < 534171521 then
                if k = 534171076 then 4697360257682 else 0
              else
                if k = 534171521 then 4538391441713 else 0
            else
              if k < 534361540 then
                if k = 534361512 then 4697360810642 else 0
              else
                if k < 534361985 then
                  if k = 534361540 then 4697360810507 else 0
                else
                  if k = 534361985 then 4538390888753 else 0
        else
          if k < 534552449 then
            if k < 534425473 then
              if k < 534425028 then
                if k = 534425000 then 5857001427467 else 0
              else
                if k = 534425028 then 5857001427602 else 0
            else
              if k < 534551976 then
                if k = 534425473 then 3378750271793 else 0
              else
                if k < 534552004 then
                  if k = 534551976 then 5893240214026 else 0
                else
                  if k = 534552004 then 5893240214161 else 0
          else
            if k < 535154116 then
              if k < 535154088 then
                if k = 534552449 then 3922332070192 else 0
              else
                if k = 535154088 then 5893382324883 else 0
            else
              if k < 535154561 then
                if k = 535154116 then 5313561186963 else 0
              else
                if k < 535408040 then
                  if k = 535154561 then 4574771786030 else 0
                else
                  if k = 535408040 then 5313561739923 else 0
    else
      if k < 800318888 then
        if k < 771182465 then
          if k < 771086760 then
            if k < 770959784 then
              if k < 535408513 then
                if k = 535408068 then 5893381771923 else 0
              else
                if k = 535408513 then 3994951201070 else 0
            else
              if k < 770959812 then
                if k = 770959784 then 5893382324882 else 0
              else
                if k < 770960257 then
                  if k = 770959812 then 5893382324747 else 0
                else
                  if k = 770960257 then 3342652490033 else 0
          else
            if k < 771087233 then
              if k < 771086788 then
                if k = 771086760 then 5857143538321 else 0
              else
                if k = 771086788 then 5857143538186 else 0
            else
              if k < 771181992 then
                if k = 771087233 then 3994950648112 else 0
              else
                if k < 771182020 then
                  if k = 771181992 then 4661263028747 else 0
                else
                  if k = 771182020 then 4661263028882 else 0
        else
          if k < 771435972 then
            if k < 771340740 then
              if k < 771340712 then
                if k = 771182465 then 4574771786033 else 0
              else
                if k = 771340712 then 4661263581842 else 0
            else
              if k < 771341185 then
                if k = 771340740 then 4661263581707 else 0
              else
                if k < 771435944 then
                  if k = 771341185 then 4574771233073 else 0
                else
                  if k = 771435944 then 5857142985226 else 0
          else
            if k < 771562920 then
              if k < 771436417 then
                if k = 771435972 then 5857142985361 else 0
              else
                if k = 771436417 then 3994951201072 else 0
            else
              if k < 771562948 then
                if k = 771562920 then 5893381771787 else 0
              else
                if k < 771563393 then
                  if k = 771562948 then 5893381771922 else 0
                else
                  if k = 771563393 then 3342653042993 else 0
      else
        if k < 800699844 then
          if k < 800446337 then
            if k < 800319361 then
              if k < 800318916 then
                if k = 800318888 then 5893240767122 else 0
              else
                if k = 800318916 then 5893240766987 else 0
            else
              if k < 800445864 then
                if k = 800319361 then 3342510932273 else 0
              else
                if k < 800445892 then
                  if k = 800445864 then 5857001980561 else 0
                else
                  if k = 800445892 then 5857001980426 else 0
          else
            if k < 800509380 then
              if k < 800509352 then
                if k = 800446337 then 3994809090352 else 0
              else
                if k = 800509352 then 4661121470987 else 0
            else
              if k < 800509825 then
                if k = 800509380 then 4661121471122 else 0
              else
                if k < 800699816 then
                  if k = 800509825 then 4574630228273 else 0
                else
                  if k = 800699816 then 4661122024082 else 0
        else
          if k < 800890280 then
            if k < 800763304 then
              if k < 800700289 then
                if k = 800699844 then 4661122023947 else 0
              else
                if k = 800700289 then 4574629675313 else 0
            else
              if k < 800763332 then
                if k = 800763304 then 5857001427466 else 0
              else
                if k < 800763777 then
                  if k = 800763332 then 5857001427601 else 0
                else
                  if k = 800763777 then 3994809643312 else 0
          else
            if k < 803458472 then
              if k < 800890308 then
                if k = 800890280 then 5893240214027 else 0
              else
                if k < 800890753 then
                  if k = 800890308 then 5893240214162 else 0
                else
                  if k = 800890753 then 3342511485233 else 0
            else
              if k < 803458500 then
                if k = 803458472 then 5857143538323 else 0
              else
                if k < 803458945 then
                  if k = 803458500 then 5241083613843 else 0
                else
                  if k = 803458945 then 4538532999470 else 0
  else
    if k < 937668036 then
      if k < 872226689 then
        if k < 871845316 then
          if k < 871623553 then
            if k < 803839873 then
              if k < 803839428 then
                if k = 803839400 then 5241084166803 else 0
              else
                if k = 803839428 then 5857142985363 else 0
            else
              if k < 871623080 then
                if k = 803839873 then 3922473627950 else 0
              else
                if k < 871623108 then
                  if k = 871623080 then 5313561739922 else 0
                else
                  if k = 871623108 then 5313561739787 else 0
          else
            if k < 871750084 then
              if k < 871750056 then
                if k = 871623553 then 3922473074993 else 0
              else
                if k = 871750056 then 5241084166802 else 0
            else
              if k < 871750529 then
                if k = 871750084 then 5241084166667 else 0
              else
                if k < 871845288 then
                  if k = 871750529 then 3994950648113 else 0
                else
                  if k = 871845288 then 4697501815306 else 0
        else
          if k < 872099240 then
            if k < 872004008 then
              if k < 871845761 then
                if k = 871845316 then 4697501815441 else 0
              else
                if k = 871845761 then 4574771786032 else 0
            else
              if k < 872004036 then
                if k = 872004008 then 4697502368401 else 0
              else
                if k < 872004481 then
                  if k = 872004036 then 4697502368266 else 0
                else
                  if k = 872004481 then 4574771233072 else 0
          else
            if k < 872099713 then
              if k < 872099268 then
                if k = 872099240 then 5241083613707 else 0
              else
                if k = 872099268 then 5241083613842 else 0
            else
              if k < 872226216 then
                if k = 872099713 then 3994951201073 else 0
              else
                if k < 872226244 then
                  if k = 872226216 then 5313561186827 else 0
                else
                  if k = 872226244 then 5313561186962 else 0
      else
        if k < 930723240 then
          if k < 930469316 then
            if k < 930342340 then
              if k < 930342312 then
                if k = 872226689 then 3922473627953 else 0
              else
                if k = 930342312 then 5313420182162 else 0
            else
              if k < 930342785 then
                if k = 930342340 then 5313420182027 else 0
              else
                if k < 930469288 then
                  if k = 930342785 then 3922331517233 else 0
                else
                  if k = 930469288 then 5240942609042 else 0
          else
            if k < 930532776 then
              if k < 930469761 then
                if k = 930469316 then 5240942608907 else 0
              else
                if k = 930469761 then 3994809090353 else 0
            else
              if k < 930532804 then
                if k = 930532776 then 4697360257546 else 0
              else
                if k < 930533249 then
                  if k = 930532804 then 4697360257681 else 0
                else
                  if k = 930533249 then 4574630228272 else 0
        else
          if k < 930787201 then
            if k < 930723713 then
              if k < 930723268 then
                if k = 930723240 then 4697360810641 else 0
              else
                if k = 930723268 then 4697360810506 else 0
            else
              if k < 930786728 then
                if k = 930723713 then 4574629675312 else 0
              else
                if k < 930786756 then
                  if k = 930786728 then 5240942055947 else 0
                else
                  if k = 930786756 then 5240942056082 else 0
          else
            if k < 930913732 then
              if k < 930913704 then
                if k = 930787201 then 3994809643313 else 0
              else
                if k = 930913704 then 5313419629067 else 0
            else
              if k < 930914177 then
                if k = 930913732 then 5313419629202 else 0
              else
                if k < 937668008 then
                  if k = 930914177 then 3922332070193 else 0
                else
                  if k = 937668008 then 4697502368403 else 0
    else
      if k < 1031384488 then
        if k < 1002024833 then
          if k < 1001770408 then
            if k < 937794984 then
              if k < 937668481 then
                if k = 937668036 then 4661263028883 else 0
              else
                if k = 937668481 then 3378891829550 else 0
            else
              if k < 937795012 then
                if k = 937794984 then 4661263581843 else 0
              else
                if k < 937795457 then
                  if k = 937795012 then 4697501815443 else 0
                else
                  if k = 937795457 then 3342653042990 else 0
          else
            if k < 1001770881 then
              if k < 1001770436 then
                if k = 1001770408 then 5893382324884 else 0
              else
                if k = 1001770436 then 5313419629204 else 0
            else
              if k < 1002024360 then
                if k = 1001770881 then 4574771786031 else 0
              else
                if k < 1002024388 then
                  if k = 1002024360 then 5313420182164 else 0
                else
                  if k = 1002024388 then 5893381771924 else 0
        else
          if k < 1004117444 then
            if k < 1003736516 then
              if k < 1003736488 then
                if k = 1002024833 then 3994809643311 else 0
              else
                if k = 1003736488 then 5857143538324 else 0
            else
              if k < 1003736961 then
                if k = 1003736516 then 5240942056084 else 0
              else
                if k < 1004117416 then
                  if k = 1003736961 then 4538532999471 else 0
                else
                  if k = 1004117416 then 5240942609044 else 0
          else
            if k < 1031130536 then
              if k < 1004117889 then
                if k = 1004117444 then 5857142985364 else 0
              else
                if k = 1004117889 then 3922332070191 else 0
            else
              if k < 1031130564 then
                if k = 1031130536 then 5893240767124 else 0
              else
                if k < 1031131009 then
                  if k = 1031130564 then 5313561186964 else 0
                else
                  if k = 1031131009 then 4574630228271 else 0
      else
        if k < 1047776708 then
          if k < 1037283201 then
            if k < 1031384961 then
              if k < 1031384516 then
                if k = 1031384488 then 5313561739924 else 0
              else
                if k = 1031384516 then 5893240214164 else 0
            else
              if k < 1037282728 then
                if k = 1031384961 then 3994951201071 else 0
              else
                if k < 1037282756 then
                  if k = 1037282728 then 4697502368404 else 0
                else
                  if k = 1037282756 then 4661121471124 else 0
          else
            if k < 1037409732 then
              if k < 1037409704 then
                if k = 1037283201 then 3378891829551 else 0
              else
                if k = 1037409704 then 4661122024084 else 0
            else
              if k < 1037410177 then
                if k = 1037409732 then 4697501815444 else 0
              else
                if k < 1047776680 then
                  if k = 1037410177 then 3342511485231 else 0
                else
                  if k = 1047776680 then 5857001980564 else 0
        else
          if k < 1051962792 then
            if k < 1048157608 then
              if k < 1047777153 then
                if k = 1047776708 then 5241083613844 else 0
              else
                if k = 1047777153 then 4538391441711 else 0
            else
              if k < 1048157636 then
                if k = 1048157608 then 5241084166804 else 0
              else
                if k < 1048158081 then
                  if k = 1048157636 then 5857001427604 else 0
                else
                  if k = 1048158081 then 3922473627951 else 0
          else
            if k < 1052089768 then
              if k < 1051962820 then
                if k = 1051962792 then 4697360810644 else 0
              else
                if k < 1051963265 then
                  if k = 1051962820 then 4661263028884 else 0
                else
                  if k = 1051963265 then 3378750271791 else 0
            else
              if k < 1052089796 then
                if k = 1052089768 then 4661263581844 else 0
              else
                if k < 1052090241 then
                  if k = 1052089796 then 4697360257684 else 0
                else
                  if k = 1052090241 then 3342653042991 else 0

def tenCase (w : Nat) : List Nat × List Nat := residualCases[w%9]!
def tenMap (w : Nat) (i : Fin 10) : Fin 16 :=
  ⟨(w/9/16^i.val)%16,Nat.mod_lt _ (by decide)⟩

theorem tenCase_mem (w : Nat) : tenCase w∈residualCases := by
  unfold tenCase
  have h : w%9<residualCases.length := by
    change w%9<9
    exact Nat.mod_lt _ (by decide)
  rw [getElem!_pos residualCases (w%9) h]
  exact List.getElem_mem h

def tenWitnessOK (l : Fin 1024) (b c : Fin 32) (q : Fin 1024) : Bool :=
  let w := tenWitness (tenKey l b c q)
  let p := tenMap w
  let m := tenCase w
  decide ((List.finRange 10).map p).Nodup &&
    (List.finRange 10).all (fun i =>
      (List.finRange 10).all (fun j => !tenAdj l b c q i j || residualAdj m.1 (p i) (p j)))

def checkTen (l : Fin 1024) : Bool :=
  rowChoices10.all (fun b => rowChoices10.all (fun c =>
    coreChoices10.all (fun q => !tenValid b c q || tenWitnessOK l b c q)))

theorem checkTen_0 : checkTen 424=true := by decide
theorem checkTen_1 : checkTen 452=true := by decide
theorem checkTen_2 : checkTen 897=true := by decide
theorem checkTen_all (l : Fin 1024) (hl : l∈lowChoices10) : checkTen l=true := by
  have h : l=424 ∨ l=452 ∨ l=897 := by simpa [lowChoices10] using hl
  rcases h with rfl|rfl|rfl
  · exact checkTen_0
  · exact checkTen_1
  · exact checkTen_2

theorem ten_code_covered (l : Fin 1024) (b c : Fin 32) (q : Fin 1024)
    (hl : lowValid10 l=true) (hb : rowValid10 b=true) (hc : rowValid10 c=true)
    (hq : coreValid10 q=true) (hv : tenValid b c q=true) :
    tenWitnessOK l b c q=true := by
  have h := List.all_eq_true.mp (checkTen_all l (lowChoices10_cover l hl)) b
    (rowChoices10_cover b hb)
  have h' := List.all_eq_true.mp h c (rowChoices10_cover c hc)
  have h'' := List.all_eq_true.mp h' q (coreChoices10_cover q hq)
  simpa [hv] using h''

theorem ten_code_embedding (l : Fin 1024) (b c : Fin 32) (q : Fin 1024)
    (hl : lowValid10 l=true) (hb : rowValid10 b=true) (hc : rowValid10 c=true)
    (hq : coreValid10 q=true) (hv : tenValid b c q=true) :
    ∃ m∈residualCases, ∃ p : Fin 10 ↪ Fin 16,
      ∀ i j, tenAdj l b c q i j=true → residualAdj m.1 (p i) (p j)=true := by
  let w := tenWitness (tenKey l b c q)
  let p := tenMap w
  let m := tenCase w
  have h := ten_code_covered l b c q hl hb hc hq hv
  change (decide ((List.finRange 10).map p).Nodup &&
    (List.finRange 10).all (fun i =>
      (List.finRange 10).all (fun j => !tenAdj l b c q i j || residualAdj m.1 (p i) (p j))))=true at h
  obtain ⟨hn,hr⟩ := Bool.and_eq_true_iff.mp h
  have hn' := of_decide_eq_true hn
  have hi : Function.Injective p := fun i j he =>
    List.inj_on_of_nodup_map hn' (by simp) (by simp) he
  refine ⟨m,tenCase_mem w,⟨p,hi⟩,?_⟩
  intro i j he
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hr i (by simp)) j (by simp)
  simpa [he] using hh

end Main7A2.Collab.OneTwoCertificates
#print axioms Main7A2.Collab.OneTwoCertificates.ten_code_embedding
