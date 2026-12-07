import Main7A2.CollabOneTwoTwoClosed
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Main7A2.Collab.OneTwoCertificates

/-- Internal edges of R,W,C have only three possible population profiles. -/
theorem four_case_edge_counts (r w c : Nat) (hr : r ≤ 3) (hw : w ≤ 6)
    (h : r+w=8+c) :
    (r=2 ∧ w=6 ∧ c=0) ∨ (r=3 ∧ w=5 ∧ c=0) ∨ (r=3 ∧ w=6 ∧ c=1) := by omega

abbrev RRows4 := Fin 16 × Fin 16 × Fin 16
abbrev WRows4 := Fin 16 × Fin 16 × Fin 16 × Fin 16

def maskR4 (r : RRows4) (i : Fin 3) : Fin 16 :=
  if i.val=0 then r.1 else if i.val=1 then r.2.1 else r.2.2

def maskW4 (w : WRows4) (i : Fin 4) : Fin 16 :=
  if i.val=0 then w.1 else if i.val=1 then w.2.1 else if i.val=2 then w.2.2.1 else w.2.2.2

def maskDegree4 (a : Fin 16) : Nat := countTrue (fun j : Fin 4 => a.val.testBit j.val)
def masks4 (d : Nat) : List (Fin 16) := (List.finRange 16).filter (fun a => maskDegree4 a == d)

def sortedR4 (t : Fin 3) (r : RRows4) : Bool :=
  if t.val=0 then decide (r.1.val ≤ r.2.2.val)
  else decide (r.1.val ≤ r.2.1.val) && decide (r.2.1.val ≤ r.2.2.val)

def sortedW4 (t : Fin 3) (w : WRows4) : Bool :=
  if t.val=1 then decide (w.1.val ≤ w.2.1.val) && decide (w.2.2.1.val ≤ w.2.2.2.val)
  else decide (w.1.val ≤ w.2.1.val) && decide (w.2.1.val ≤ w.2.2.1.val) && decide (w.2.2.1.val ≤ w.2.2.2.val)

def rowsR4 (t : Fin 3) : List RRows4 :=
  let xs := masks4 (if t.val=0 then 3 else 2)
  (xs.flatMap (fun a => (masks4 2).flatMap (fun b => xs.map (fun c => (a,b,c))))).filter (sortedR4 t)

def rowsW4 (t : Fin 3) : List WRows4 :=
  let xs := masks4 (if t.val=1 then 3 else 2)
  (xs.flatMap (fun a => xs.flatMap (fun b => (masks4 2).flatMap (fun c => (masks4 2).map (fun d => (a,b,c,d)))))).filter (sortedW4 t)

def cleanValid4 (t : Fin 3) (r : RRows4) (w : WRows4) : Bool :=
  (List.finRange 4).all (fun j =>
    countTrue (fun i : Fin 3 => (maskR4 r i).val.testBit j.val)+
    countTrue (fun i : Fin 4 => (maskW4 w i).val.testBit j.val) ==
    (if t.val=2 && j.val<2 then 3 else 4))

def residualAdj4 (t : Fin 3) (r : RRows4) (w : WRows4) (i j : Fin 11) : Bool :=
  let x := min i.val j.val
  let y := max i.val j.val
  if x=y then false
  else if y<3 then !(t.val==0 && x==0 && y==2)
  else if hx : x<3 then
    if y<7 then (maskR4 r ⟨x,hx⟩).val.testBit (y-3)
    else false
  else if y<7 then t.val==2 && x==3 && y==4
  else if x<7 then (maskW4 w ⟨y-7,by
    have hy : y<11 := max_lt i.isLt j.isLt
    omega⟩).val.testBit (x-3)
  else !(t.val==1 && x==7 && y==8)

def key4 (r : RRows4) (w : WRows4) : Nat :=
  r.1.val + 16*(r.2.1.val + 16*(r.2.2.val + 16*(w.1.val + 16*(w.2.1.val + 16*(w.2.2.1.val + 16*w.2.2.2.val)))))

/-- Witnesses for 607 sorted matrices, using the existing 76 checked tables. -/
def witness4_0 (k : Nat) : Nat :=
  if k < 207830445 then
    if k < 177553005 then
      if k < 160852935 then
        if k < 157703115 then
          if k < 157630155 then
            if k < 157499085 then
              if k < 156581550 then
                if k == 156450510 then 15394232863700 else 0
              else
                if k == 156581550 then 15586777240340 else 0
            else
              if k < 157630110 then
                if k == 157499085 then 17186395507622 else 0
              else
                if k < 157630125 then
                  if k == 157630110 then 15734881763066 else 0
                else
                  if k == 157630125 then 15409054240825 else 0
          else
            if k < 157695405 then
              if k < 157638315 then
                if k == 157630155 then 15394232863705 else 0
              else
                if k == 157638315 then 17186417761942 else 0
            else
              if k < 157695435 then
                if k == 157695405 then 15586789379067 else 0
              else
                if k < 157695645 then
                  if k == 157695435 then 15394233875264 else 0
                else
                  if k == 157695645 then 15586779272583 else 0
        else
          if k < 160841310 then
            if k < 157703835 then
              if k < 157703595 then
                if k == 157703115 then 15586767124747 else 0
              else
                if k == 157703595 then 15394256138704 else 0
            else
              if k < 157707675 then
                if k == 157703835 then 15586790399743 else 0
              else
                if k < 160775790 then
                  if k == 157707675 then 15394246013981 else 0
                else
                  if k == 160775790 then 19659840776860 else 0
          else
            if k < 160849470 then
              if k < 160841325 then
                if k == 160841310 then 19659976325907 else 0
              else
                if k < 160841415 then
                  if k == 160841325 then 19659840776863 else 0
                else
                  if k == 160841415 then 17512221006744 else 0
            else
              if k < 160849515 then
                if k == 160849470 then 19659998580227 else 0
              else
                if k < 160849575 then
                  if k == 160849515 then 19659851904023 else 0
                else
                  if k == 160849575 then 17512243261064 else 0
      else
        if k < 173366955 then
          if k < 160853655 then
            if k < 160853415 then
              if k < 160853355 then
                if k == 160852935 then 15394233875270 else 0
              else
                if k == 160853355 then 19659840776868 else 0
            else
              if k < 160853565 then
                if k == 160853415 then 15394256129590 else 0
              else
                if k < 160853595 then
                  if k == 160853565 then 19659998580230 else 0
                else
                  if k == 160853595 then 19659976325910 else 0
          else
            if k < 173358750 then
              if k < 161050215 then
                if k == 160853655 then 15394246013988 else 0
              else
                if k < 173227725 then
                  if k == 161050215 then 17556785282541 else 0
                else
                  if k == 173227725 then 15394232863702 else 0
            else
              if k < 173358765 then
                if k == 173358750 then 15586790390627 else 0
              else
                if k < 173358795 then
                  if k == 173358765 then 15586777240343 else 0
                else
                  if k == 173358795 then 15394232863704 else 0
        else
          if k < 174414795 then
            if k < 174407085 then
              if k < 174276045 then
                if k == 173366955 then 15394243990861 else 0
              else
                if k == 174276045 then 15394233875260 else 0
            else
              if k < 174407115 then
                if k == 174407085 then 15409054240826 else 0
              else
                if k < 174407325 then
                  if k == 174407115 then 15557146624825 else 0
                else
                  if k == 174407325 then 15734881772185 else 0
          else
            if k < 174472605 then
              if k < 174415275 then
                if k == 174414795 then 15394232863707 else 0
              else
                if k < 174415515 then
                  if k == 174415275 then 15394256138703 else 0
                else
                  if k == 174415515 then 15734892899344 else 0
            else
              if k < 174480795 then
                if k == 174472605 then 15586779263460 else 0
              else
                if k < 177552990 then
                  if k == 174480795 then 17556677045622 else 0
                else
                  if k == 177552990 then 21274160045626 else 0
    else
      if k < 178601415 then
        if k < 177626685 then
          if k < 177618285 then
            if k < 177561150 then
              if k < 177553095 then
                if k == 177553005 then 17690077532185 else 0
              else
                if k == 177553095 then 17512221006745 else 0
            else
              if k < 177561195 then
                if k == 177561150 then 15394524192987 else 0
              else
                if k < 177561255 then
                  if k == 177561195 then 15735135664624 else 0
                else
                  if k == 177561255 then 15394377516783 else 0
          else
            if k < 177626055 then
              if k < 177618375 then
                if k == 177618285 then 17690077532186 else 0
              else
                if k < 177618525 then
                  if k == 177618375 then 19304262263465 else 0
                else
                  if k == 177618525 then 21274160054745 else 0
            else
              if k < 177626475 then
                if k == 177626055 then 15394232863711 else 0
              else
                if k < 177626535 then
                  if k == 177626475 then 19659975314349 else 0
                else
                  if k == 177626535 then 15394256129589 else 0
        else
          if k < 177630615 then
            if k < 177626775 then
              if k < 177626715 then
                if k == 177626685 then 15557436942551 else 0
              else
                if k == 177626715 then 21466826821029 else 0
            else
              if k < 177630525 then
                if k == 177626775 then 17201107636269 else 0
              else
                if k < 177630555 then
                  if k == 177630525 then 17186565449707 else 0
                else
                  if k == 177630555 then 21111259434784 else 0
          else
            if k < 177827175 then
              if k < 177823335 then
                if k == 177630615 then 17186420796623 else 0
              else
                if k < 177825735 then
                  if k == 177823335 then 15587033165022 else 0
                else
                  if k == 177825735 then 17556651756627 else 0
            else
              if k < 177827415 then
                if k == 177827175 then 17556919829143 else 0
              else
                if k < 178601325 then
                  if k == 177827415 then 21303914080584 else 0
                else
                  if k == 178601325 then 19659975314347 else 0
      else
        if k < 178675095 then
          if k < 178609725 then
            if k < 178609095 then
              if k < 178601565 then
                if k == 178601415 then 17512222018304 else 0
              else
                if k == 178601565 then 19659842809103 else 0
            else
              if k < 178609515 then
                if k == 178609095 then 15394232863710 else 0
              else
                if k < 178609575 then
                  if k == 178609515 then 19659975314350 else 0
                else
                  if k == 178609575 then 15394243990868 else 0
          else
            if k < 178666845 then
              if k < 178609755 then
                if k == 178609725 then 15394524192990 else 0
              else
                if k < 178609815 then
                  if k == 178609755 then 19659842799988 else 0
                else
                  if k == 178609815 then 15394257141150 else 0
            else
              if k < 178675005 then
                if k == 178666845 then 19659842799980 else 0
              else
                if k < 178675035 then
                  if k == 178675005 then 19674809841747 else 0
                else
                  if k == 178675035 then 19674665188663 else 0
        else
          if k < 178937175 then
            if k < 178871655 then
              if k < 178870215 then
                if k == 178675095 then 17556677045624 else 0
              else
                if k == 178870215 then 19674518512467 else 0
            else
              if k < 178871895 then
                if k == 178871655 then 17556919829144 else 0
              else
                if k < 178875735 then
                  if k == 178871895 then 19674786584983 else 0
                else
                  if k == 178875735 then 19659854938702 else 0
          else
            if k < 206782125 then
              if k < 204685005 then
                if k == 178937175 then 17556787305661 else 0
              else
                if k < 206782110 then
                  if k == 204685005 then 15394232863701 else 0
                else
                  if k == 206782110 then 15394246013987 else 0
            else
              if k < 206782155 then
                if k == 206782125 then 15734879739944 else 0
              else
                if k < 206913195 then
                  if k == 206782155 then 15394232863703 else 0
                else
                  if k == 206913195 then 15586777240342 else 0
  else
    if k < 212221245 then
      if k < 211180395 then
        if k < 210976365 then
          if k < 207961755 then
            if k < 207830685 then
              if k < 207830475 then
                if k == 207830445 then 15394243990867 else 0
              else
                if k == 207830475 then 15394233875263 else 0
            else
              if k < 207961035 then
                if k == 207830685 then 15734881772184 else 0
              else
                if k < 207961515 then
                  if k == 207961035 then 15394232863706 else 0
                else
                  if k == 207961515 then 15586789388185 else 0
          else
            if k < 208027035 then
              if k < 207969195 then
                if k == 207961755 then 15749703149305 else 0
              else
                if k == 207969195 then 15394256129580 else 0
            else
              if k < 208034715 then
                if k == 208027035 then 15586779263462 else 0
              else
                if k < 210976350 then
                  if k == 208034715 then 15586790390620 else 0
                else
                  if k == 210976350 then 15394490811507 else 0
        else
          if k < 211172295 then
            if k < 211107390 then
              if k < 210976455 then
                if k == 210976365 then 15735124537464 else 0
              else
                if k == 210976455 then 15394355262463 else 0
            else
              if k < 211107435 then
                if k == 211107390 then 21303813927026 else 0
              else
                if k < 211107495 then
                  if k == 211107435 then 17719709159265 else 0
                else
                  if k == 211107495 then 17556674010945 else 0
          else
            if k < 211172925 then
              if k < 211172715 then
                if k == 211172295 then 15394233875269 else 0
              else
                if k < 211172775 then
                  if k == 211172715 then 17690077532189 else 0
                else
                  if k == 211172775 then 15394243990871 else 0
            else
              if k < 211172955 then
                if k == 211172925 then 21466849075349 else 0
              else
                if k < 211173015 then
                  if k == 211172955 then 15557403561071 else 0
                else
                  if k == 211173015 then 17201096509109 else 0
      else
        if k < 212024775 then
          if k < 211184955 then
            if k < 211181115 then
              if k < 211180455 then
                if k == 211180395 then 17690088659346 else 0
              else
                if k == 211180455 then 19304295644945 else 0
            else
              if k < 211184475 then
                if k == 211181115 then 21274193436225 else 0
              else
                if k < 211184535 then
                  if k == 211184475 then 17186543195387 else 0
                else
                  if k == 211184535 then 17186431923783 else 0
          else
            if k < 211381095 then
              if k < 211369575 then
                if k == 211184955 then 21111281698224 else 0
              else
                if k < 211380135 then
                  if k == 211369575 then 15587022037862 else 0
                else
                  if k == 211380135 then 17556674010947 else 0
            else
              if k < 211381815 then
                if k == 211381095 then 17556930956303 else 0
              else
                if k < 212024685 then
                  if k == 211381815 then 21303936334904 else 0
                else
                  if k == 212024685 then 15394488788387 else 0
        else
          if k < 212155965 then
            if k < 212155335 then
              if k < 212024925 then
                if k == 212024775 then 15394356274023 else 0
              else
                if k == 212024925 then 15735126569704 else 0
            else
              if k < 212155755 then
                if k == 212155335 then 15394232863709 else 0
              else
                if k < 212155815 then
                  if k == 212155755 then 15557401537951 else 0
                else
                  if k == 212155815 then 17201094485989 else 0
          else
            if k < 212163435 then
              if k < 212155995 then
                if k == 212155965 then 21303813927029 else 0
              else
                if k < 212156055 then
                  if k == 212155995 then 17690079555309 else 0
                else
                  if k == 212156055 then 15394246013991 else 0
            else
              if k < 212163495 then
                if k == 212163435 then 17186540160707 else 0
              else
                if k < 212164155 then
                  if k == 212163495 then 17186429900663 else 0
                else
                  if k == 212164155 then 21111280686664 else 0
    else
      if k < 214121835 then
        if k < 212426295 then
          if k < 212229435 then
            if k < 212221335 then
              if k < 212221275 then
                if k == 212221245 then 21303814938586 else 0
              else
                if k == 212221275 then 17719712193945 else 0
            else
              if k < 212228955 then
                if k == 212221335 then 17556677045625 else 0
              else
                if k < 212229015 then
                  if k == 212228955 then 17719712193946 else 0
                else
                  if k == 212229015 then 19348728417945 else 0
          else
            if k < 212418135 then
              if k < 212416455 then
                if k == 212229435 then 21303814947705 else 0
              else
                if k < 212417895 then
                  if k == 212416455 then 15394355262466 else 0
                else
                  if k == 212417895 then 15587156584465 else 0
            else
              if k < 212424615 then
                if k == 212418135 then 15750070345585 else 0
              else
                if k < 212425575 then
                  if k == 212424615 then 17186417761946 else 0
                else
                  if k == 212425575 then 19171248201945 else 0
        else
          if k < 212483415 then
            if k < 212429655 then
              if k < 212428695 then
                if k == 212426295 then 21126213335385 else 0
              else
                if k == 212428695 then 17512246295746 else 0
            else
              if k < 212430135 then
                if k == 212429655 then 19659988473745 else 0
              else
                if k < 212440935 then
                  if k == 212430135 then 21452039846065 else 0
                else
                  if k == 212440935 then 15394623325860 else 0
          else
            if k < 212491575 then
              if k < 212490135 then
                if k == 212483415 then 15587024060982 else 0
              else
                if k < 212491095 then
                  if k == 212490135 then 17556677045627 else 0
                else
                  if k == 212491095 then 17556932979423 else 0
            else
              if k < 212506455 then
                if k == 212491575 then 21303937346464 else 0
              else
                if k < 214121415 then
                  if k == 212506455 then 15587157586900 else 0
                else
                  if k == 214121415 then 15394232863708 else 0
      else
        if k < 214326075 then
          if k < 214252395 then
            if k < 214122045 then
              if k < 214121895 then
                if k == 214121835 then 15394488788390 else 0
              else
                if k == 214121895 then 15394243990870 else 0
            else
              if k < 214122075 then
                if k == 214122045 then 19659876181468 else 0
              else
                if k < 214122135 then
                  if k == 214122075 then 15394490811510 else 0
                else
                  if k == 214122135 then 15394246013990 else 0
          else
            if k < 214317915 then
              if k < 214252455 then
                if k == 214252395 then 19674796691467 else 0
              else
                if k < 214253115 then
                  if k == 214252455 then 17556686149664 else 0
                else
                  if k == 214253115 then 19674686440543 else 0
            else
              if k < 214317975 then
                if k == 214317915 then 19674798714587 else 0
              else
                if k < 214318395 then
                  if k == 214317975 then 17556688172784 else 0
                else
                  if k == 214318395 then 19674687452103 else 0
        else
          if k < 214579095 then
            if k < 214514535 then
              if k < 214513575 then
                if k == 214326075 then 19659876181460 else 0
              else
                if k == 214513575 then 19674551893947 else 0
            else
              if k < 214515255 then
                if k == 214514535 then 17556930956304 else 0
              else
                if k < 214526775 then
                  if k == 214515255 then 19674808839303 else 0
                else
                  if k == 214526775 then 19659877193022 else 0
          else
            if k < 214588215 then
              if k < 214580055 then
                if k == 214579095 then 19674553917067 else 0
              else
                if k < 214580535 then
                  if k == 214580055 then 17556932979424 else 0
                else
                  if k == 214580535 then 19674809850863 else 0
            else
              if k < 214603575 then
                if k == 214588215 then 19659876181462 else 0
              else
                if k < 214711095 then
                  if k == 214603575 then 19659998580220 else 0
                else
                  if k == 214711095 then 17556820687141 else 0

def witness4_1 (k : Nat) : Nat :=
  if k < 173767830 then
    if k < 154893510 then
      if k < 104709270 then
        if k < 88005270 then
          if k < 54455445 then
            if k < 54426825 then
              if k < 54377670 then
                if k < 54361290 then
                  if k == 54230220 then 15394232855352 else 0
                else
                  if k == 54361290 then 15394232855355 else 0
              else
                if k < 54385830 then
                  if k == 54377670 then 15394355254115 else 0
                else
                  if k == 54385830 then 15394377525923 else 0
            else
              if k < 54451350 then
                if k < 54443205 then
                  if k == 54426825 then 15394233866915 else 0
                else
                  if k == 54443205 then 15394356265675 else 0
              else
                if k < 54451365 then
                  if k == 54451350 then 15409044116891 else 0
                else
                  if k < 54451395 then
                    if k == 54451365 then 15394232855371 else 0
                  else
                    if k == 54451395 then 15394232855360 else 0
          else
            if k < 87939750 then
              if k < 87801030 then
                if k < 87784650 then
                  if k == 54455445 then 15394380560603 else 0
                else
                  if k == 87784650 then 15394232855354 else 0
              else
                if k < 87915690 then
                  if k == 87801030 then 15394355254113 else 0
                else
                  if k < 87932070 then
                    if k == 87915690 then 17186284245154 else 0
                  else
                    if k == 87932070 then 15394488789924 else 0
            else
              if k < 87997590 then
                if k < 87981225 then
                  if k == 87939750 then 17186417753593 else 0
                else
                  if k == 87981225 then 15394246015522 else 0
              else
                if k < 87997605 then
                  if k == 87997590 then 15394355254890 else 0
                else
                  if k < 87997635 then
                    if k == 87997605 then 15394356266448 else 0
                  else
                    if k == 87997635 then 15394356265679 else 0
        else
          if k < 90028710 then
            if k < 88009365 then
              if k < 88005795 then
                if k < 88005285 then
                  if k == 88005270 then 17186417754370 else 0
                else
                  if k == 88005285 then 17186429892319 else 0
              else
                if k < 88009110 then
                  if k == 88005795 then 17186429909808 else 0
                else
                  if k == 88009110 then 15394380543117 else 0
            else
              if k < 89881770 then
                if k < 88009875 then
                  if k == 88009365 then 15394380560606 else 0
                else
                  if k == 88009875 then 17186431932926 else 0
              else
                if k < 89898150 then
                  if k == 89881770 then 15394243999995 else 0
                else
                  if k < 90012330 then
                    if k == 89898150 then 15394355254883 else 0
                  else
                    if k == 90012330 then 15394243982512 else 0
          else
            if k < 90102435 then
              if k < 90094230 then
                if k < 90077865 then
                  if k == 90028710 then 15409187758395 else 0
                else
                  if k == 90077865 then 15394256121235 else 0
              else
                if k < 90094245 then
                  if k == 90094230 then 15409066371211 else 0
                else
                  if k < 90094755 then
                    if k == 90094245 then 15394243982520 else 0
                  else
                    if k == 90094755 then 15394243990891 else 0
            else
              if k < 104561865 then
                if k < 90106515 then
                  if k == 90102435 then 15394389647155 else 0
                else
                  if k == 90106515 then 15394391687763 else 0
              else
                if k < 104578245 then
                  if k == 104561865 then 15394233866914 else 0
                else
                  if k < 104692905 then
                    if k == 104578245 then 15394356265673 else 0
                  else
                    if k == 104692905 then 15394243990882 else 0
      else
        if k < 106806435 then
          if k < 104782485 then
            if k < 104716965 then
              if k < 104709315 then
                if k < 104709285 then
                  if k == 104709270 then 15394355254888 else 0
                else
                  if k == 104709285 then 15394356266450 else 0
              else
                if k < 104716950 then
                  if k == 104709315 then 15394355254119 else 0
                else
                  if k == 104716950 then 15394377509206 else 0
            else
              if k < 104758425 then
                if k < 104717475 then
                  if k == 104716965 then 15394377508437 else 0
                else
                  if k == 104717475 then 17186429909806 else 0
              else
                if k < 104774805 then
                  if k == 104758425 then 17186286268274 else 0
                else
                  if k < 104782230 then
                    if k == 104774805 then 15394490813044 else 0
                  else
                    if k == 104782230 then 17201242165399 else 0
          else
            if k < 106675365 then
              if k < 104786325 then
                if k < 104782995 then
                  if k == 104782485 then 17201231055730 else 0
                else
                  if k == 104782995 then 17201242182888 else 0
              else
                if k < 106658985 then
                  if k == 104786325 then 17186420788273 else 0
                else
                  if k < 106675350 then
                    if k == 106658985 then 15394232855362 else 0
                  else
                    if k == 106675350 then 15394355254886 else 0
            else
              if k < 106789545 then
                if k < 106675395 then
                  if k == 106675365 then 17186396511606 else 0
                else
                  if k == 106675395 then 15394355254117 else 0
              else
                if k < 106805910 then
                  if k == 106789545 then 15394256121234 else 0
                else
                  if k < 106805925 then
                    if k == 106805910 then 15409187759168 else 0
                  else
                    if k == 106805925 then 15409187758399 else 0
        else
          if k < 107723925 then
            if k < 106871445 then
              if k < 106855065 then
                if k < 106814115 then
                  if k == 106806435 then 15409199914610 else 0
                else
                  if k == 106814115 then 15394389647153 else 0
              else
                if k < 106871190 then
                  if k == 106855065 then 17186297395434 else 0
                else
                  if k == 106871190 then 17201231038239 else 0
            else
              if k < 106879635 then
                if k < 106871955 then
                  if k == 106871445 then 17201231055728 else 0
                else
                  if k == 106871955 then 17201242182890 else 0
              else
                if k < 106883475 then
                  if k == 106879635 then 15394524194524 else 0
                else
                  if k < 107707545 then
                    if k == 106883475 then 17186431915433 else 0
                  else
                    if k == 107707545 then 15394246023115 else 0
          else
            if k < 107862675 then
              if k < 107854230 then
                if k < 107838105 then
                  if k == 107723925 then 15394356266443 else 0
                else
                  if k == 107838105 then 15394257150275 else 0
              else
                if k < 107854485 then
                  if k == 107854230 then 15394246005640 else 0
                else
                  if k < 107854995 then
                    if k == 107854485 then 15409067391131 else 0
                  else
                    if k == 107854995 then 15394246014011 else 0
            else
              if k < 107919765 then
                if k < 107903385 then
                  if k == 107862675 then 15394389647923 else 0
                else
                  if k == 107903385 then 15394246005632 else 0
              else
                if k < 107927955 then
                  if k == 107919765 then 15409190793075 else 0
                else
                  if k < 154631370 then
                    if k == 107927955 then 15409201920235 else 0
                  else
                    if k == 154631370 then 15394232855353 else 0
    else
      if k < 158186085 then
        if k < 157186710 then
          if k < 155114085 then
            if k < 155090070 then
              if k < 155040870 then
                if k < 155024550 then
                  if k == 154893510 then 15409165504074 else 0
                else
                  if k == 155024550 then 15394243990884 else 0
              else
                if k < 155048550 then
                  if k == 155040870 then 17186529042674 else 0
                else
                  if k == 155048550 then 17186540169833 else 0
            else
              if k < 155090115 then
                if k < 155090085 then
                  if k == 155090070 then 15394233866928 else 0
                else
                  if k == 155090085 then 15394232855370 else 0
              else
                if k < 155106405 then
                  if k == 155090115 then 15394233866919 else 0
                else
                  if k < 155113830 then
                    if k == 155106405 then 15394490813042 else 0
                  else
                    if k == 155113830 then 17186674707319 else 0
          else
            if k < 156728490 then
              if k < 155117925 then
                if k < 155114595 then
                  if k == 155114085 then 17186540160730 else 0
                else
                  if k == 155114595 then 17186674707328 else 0
              else
                if k < 155118165 then
                  if k == 155117925 then 15394502951766 else 0
                else
                  if k < 155118675 then
                    if k == 155118165 then 15394502959357 else 0
                  else
                    if k == 155118675 then 17186676730446 else 0
            else
              if k < 157006950 then
                if k < 156990630 then
                  if k == 156728490 then 15394243999993 else 0
                else
                  if k == 156990630 then 15394232855364 else 0
              else
                if k < 157121190 then
                  if k == 157006950 then 17186529042673 else 0
                else
                  if k < 157137510 then
                    if k == 157121190 then 15409187758394 else 0
                  else
                    if k == 157137510 then 17201350419794 else 0
        else
          if k < 157215795 then
            if k < 157203045 then
              if k < 157187235 then
                if k < 157186725 then
                  if k == 157186710 then 15394256121248 else 0
                else
                  if k == 157186725 then 15394256121239 else 0
              else
                if k < 157202790 then
                  if k == 157187235 then 15394243990890 else 0
                else
                  if k == 157202790 then 17186663580159 else 0
            else
              if k < 157211235 then
                if k < 157203555 then
                  if k == 157203045 then 17186663580168 else 0
                else
                  if k == 157203555 then 17186529033570 else 0
              else
                if k < 157215075 then
                  if k == 157211235 then 15394524194522 else 0
                else
                  if k < 157215315 then
                    if k == 157215075 then 15394525206086 else 0
                  else
                    if k == 157215315 then 17186687858366 else 0
          else
            if k < 158055525 then
              if k < 158039190 then
                if k < 157777065 then
                  if k == 157215795 then 15394525213677 else 0
                else
                  if k == 157777065 then 15394246015521 else 0
              else
                if k < 158039205 then
                  if k == 158039190 then 15394233866927 else 0
                else
                  if k < 158039235 then
                    if k == 158039205 then 15394232855369 else 0
                  else
                    if k == 158039235 then 15394233866918 else 0
            else
              if k < 158169765 then
                if k < 158169750 then
                  if k == 158055525 then 17186529033561 else 0
                else
                  if k == 158169750 then 15394256121247 else 0
              else
                if k < 158170275 then
                  if k == 158169765 then 15394256121238 else 0
                else
                  if k < 158185830 then
                    if k == 158170275 then 15394243990889 else 0
                  else
                    if k == 158185830 then 17186529042676 else 0
      else
        if k < 161381475 then
          if k < 158259555 then
            if k < 158235285 then
              if k < 158194275 then
                if k < 158186595 then
                  if k == 158186085 then 17201350410685 else 0
                else
                  if k == 158186595 then 17186529033565 else 0
              else
                if k < 158235030 then
                  if k == 158194275 then 17186540160721 else 0
                else
                  if k == 158235030 then 15394246005636 else 0
            else
              if k < 158251365 then
                if k < 158235795 then
                  if k == 158235285 then 15394257141165 else 0
                else
                  if k == 158235795 then 15394246014005 else 0
              else
                if k < 158251605 then
                  if k == 158251365 then 15409313201727 else 0
                else
                  if k < 158252115 then
                    if k == 158251605 then 17186664591718 else 0
                  else
                    if k == 158252115 then 17186531056689 else 0
          else
            if k < 161184870 then
              if k < 158260275 then
                if k < 158259795 then
                  if k == 158259555 then 15409335456047 else 0
                else
                  if k == 158259795 then 17186564439689 else 0
              else
                if k < 158263635 then
                  if k == 158260275 then 17186686846038 else 0
                else
                  if k < 160922790 then
                    if k == 158263635 then 15394380543121 else 0
                  else
                    if k == 160922790 then 15394232855363 else 0
            else
              if k < 161330790 then
                if k < 161315430 then
                  if k == 161184870 then 15409299047475 else 0
                else
                  if k == 161315430 then 15409310174635 else 0
              else
                if k < 161380710 then
                  if k == 161330790 then 15394488780032 else 0
                else
                  if k < 161380965 then
                    if k == 161380710 then 15394488797520 else 0
                  else
                    if k == 161380965 then 15394499915571 else 0
        else
          if k < 171825510 then
            if k < 171670725 then
              if k < 161404515 then
                if k < 161396325 then
                  if k == 161381475 then 15394488788411 else 0
                else
                  if k == 161396325 then 15394623317515 else 0
              else
                if k < 161408595 then
                  if k == 161404515 then 15394634444675 else 0
                else
                  if k < 171408585 then
                    if k == 161408595 then 15394636485283 else 0
                  else
                    if k == 171408585 then 15394233866913 else 0
            else
              if k < 171801765 then
                if k < 171801750 then
                  if k == 171670725 then 15409166515634 else 0
                else
                  if k == 171801750 then 15394233866930 else 0
              else
                if k < 171801795 then
                  if k == 171801765 then 15394232855368 else 0
                else
                  if k < 171818085 then
                    if k == 171801795 then 15394232855359 else 0
                  else
                    if k == 171818085 then 15394488788402 else 0
          else
            if k < 171891045 then
              if k < 171826275 then
                if k < 171825765 then
                  if k == 171825510 then 15394499924677 else 0
                else
                  if k == 171825765 then 15394499915566 else 0
              else
                if k < 171867285 then
                  if k == 171826275 then 17186674707326 else 0
                else
                  if k < 171883605 then
                    if k == 171867285 then 15394246014004 else 0
                  else
                    if k == 171883605 then 17186531065794 else 0
            else
              if k < 171891795 then
                if k < 171891285 then
                  if k == 171891045 then 17201353446890 else 0
                else
                  if k == 171891285 then 17201486980399 else 0
              else
                if k < 171895125 then
                  if k == 171891795 then 17201486980408 else 0
                else
                  if k < 173505705 then
                    if k == 171895125 then 17186543204513 else 0
                  else
                    if k == 173505705 then 15394243990881 else 0
  else
    if k < 205437285 then
      if k < 177700035 then
        if k < 173988915 then
          if k < 173915235 then
            if k < 173898390 then
              if k < 173767875 then
                if k < 173767845 then
                  if k == 173767830 then 15394233866929 else 0
                else
                  if k == 173767845 then 15394232855367 else 0
              else
                if k < 173784165 then
                  if k == 173767875 then 15394232855358 else 0
                else
                  if k == 173784165 then 17186531058201 else 0
            else
              if k < 173898915 then
                if k < 173898405 then
                  if k == 173898390 then 15394256121245 else 0
                else
                  if k == 173898405 then 15394243982516 else 0
              else
                if k < 173914470 then
                  if k == 173898915 then 15394243990885 else 0
                else
                  if k < 173914725 then
                    if k == 173914470 then 17186663580158 else 0
                  else
                    if k == 173914725 then 15409310165527 else 0
          else
            if k < 173980005 then
              if k < 173963670 then
                if k < 173922915 then
                  if k == 173915235 then 17186529033569 else 0
                else
                  if k == 173922915 then 15394377508441 else 0
              else
                if k < 173963925 then
                  if k == 173963670 then 15394257132798 else 0
                else
                  if k < 173964435 then
                    if k == 173963925 then 15394257141167 else 0
                  else
                    if k == 173964435 then 15394246014009 else 0
            else
              if k < 173980755 then
                if k < 173980245 then
                  if k == 173980005 then 17201353446885 else 0
                else
                  if k == 173980245 then 17186531065796 else 0
              else
                if k < 173988195 then
                  if k == 173980755 then 17186531056685 else 0
                else
                  if k < 173988435 then
                    if k == 173988195 then 17201375701209 else 0
                  else
                    if k == 173988435 then 15394524194527 else 0
        else
          if k < 174963285 then
            if k < 174832725 then
              if k < 174554265 then
                if k < 173992275 then
                  if k == 173988915 then 15394524202118 else 0
                else
                  if k == 173992275 then 17186543195401 else 0
              else
                if k < 174816405 then
                  if k == 174554265 then 15394246023113 else 0
                else
                  if k == 174816405 then 15394233866924 else 0
            else
              if k < 174946965 then
                if k < 174946710 then
                  if k == 174832725 then 17186531065793 else 0
                else
                  if k == 174946710 then 15394257132799 else 0
              else
                if k < 174947475 then
                  if k == 174946965 then 15394257141168 else 0
                else
                  if k < 174963045 then
                    if k == 174947475 then 15394246014010 else 0
                  else
                    if k == 174963045 then 17186664592488 else 0
          else
            if k < 175012245 then
              if k < 174971235 then
                if k < 174963795 then
                  if k == 174963285 then 17186664591719 else 0
                else
                  if k == 174963795 then 17186531056690 else 0
              else
                if k < 174971475 then
                  if k == 174971235 then 17186686846806 else 0
                else
                  if k < 174971955 then
                    if k == 174971475 then 15394524194526 else 0
                  else
                    if k == 174971955 then 15394524202117 else 0
            else
              if k < 175036755 then
                if k < 175028565 then
                  if k == 175012245 then 15409190793074 else 0
                else
                  if k == 175028565 then 17201353454474 else 0
              else
                if k < 177699990 then
                  if k == 175036755 then 15409335456042 else 0
                else
                  if k < 177700005 then
                    if k == 177699990 then 17186274112086 else 0
                  else
                    if k == 177700005 then 15394232855366 else 0
      else
        if k < 179164755 then
          if k < 178158675 then
            if k < 178093155 then
              if k < 178092390 then
                if k < 177962085 then
                  if k == 177700035 then 15394232855357 else 0
                else
                  if k == 177962085 then 15409165504082 else 0
              else
                if k < 178092645 then
                  if k == 178092390 then 15409310174639 else 0
                else
                  if k == 178092645 then 15409310165528 else 0
            else
              if k < 178116195 then
                if k < 178108005 then
                  if k == 178093155 then 15409444712130 else 0
                else
                  if k == 178108005 then 15394623317514 else 0
              else
                if k < 178157925 then
                  if k == 178116195 then 15394634444673 else 0
                else
                  if k < 178158165 then
                    if k == 178157925 then 17201353446888 else 0
                  else
                    if k == 178158165 then 17201353454479 else 0
          else
            if k < 179010645 then
              if k < 178181715 then
                if k < 178173525 then
                  if k == 178158675 then 17201486980410 else 0
                else
                  if k == 178173525 then 17186664591714 else 0
              else
                if k < 178185555 then
                  if k == 178181715 then 15394646593284 else 0
                else
                  if k < 178748565 then
                    if k == 178185555 then 17186676712953 else 0
                  else
                    if k == 178748565 then 15394233866923 else 0
            else
              if k < 179141205 then
                if k < 179140965 then
                  if k == 179010645 then 15409301070595 else 0
                else
                  if k == 179140965 then 15394502951771 else 0
              else
                if k < 179141715 then
                  if k == 179141205 then 15394490820640 else 0
                else
                  if k < 179156565 then
                    if k == 179141715 then 15394490811531 else 0
                  else
                    if k == 179156565 then 15394624346555 else 0
        else
          if k < 205355670 then
            if k < 204962985 then
              if k < 179221845 then
                if k < 179206485 then
                  if k == 179164755 then 15394634445443 else 0
                else
                  if k == 179206485 then 15409313209315 else 0
              else
                if k < 179230035 then
                  if k == 179221845 then 15394490803152 else 0
                else
                  if k == 179230035 then 15409446717755 else 0
            else
              if k < 205225125 then
                if k < 205225110 then
                  if k == 204962985 then 15394232855361 else 0
                else
                  if k == 205225110 then 15394233866925 else 0
              else
                if k < 205225155 then
                  if k == 205225125 then 15394232855365 else 0
                else
                  if k < 205241445 then
                    if k == 205225155 then 15394232855356 else 0
                  else
                    if k == 205241445 then 15394355254121 else 0
          else
            if k < 205372515 then
              if k < 205356195 then
                if k < 205355685 then
                  if k == 205355670 then 15394256121249 else 0
                else
                  if k == 205355685 then 15394243982518 else 0
              else
                if k < 205371750 then
                  if k == 205356195 then 15394243990887 else 0
                else
                  if k < 205372005 then
                    if k == 205371750 then 15394488797518 else 0
                  else
                    if k == 205372005 then 17201350410689 else 0
            else
              if k < 205420950 then
                if k < 205380195 then
                  if k == 205372515 then 15394488788407 else 0
                else
                  if k == 205380195 then 17186564439681 else 0
              else
                if k < 205421205 then
                  if k == 205420950 then 15394246005638 else 0
                else
                  if k < 205421715 then
                    if k == 205421205 then 15394257141169 else 0
                  else
                    if k == 205421715 then 15394246014007 else 0
    else
      if k < 211253925 then
        if k < 207535155 then
          if k < 207321765 then
            if k < 205445715 then
              if k < 205438035 then
                if k < 205437525 then
                  if k == 205437285 then 17201353446889 else 0
                else
                  if k == 205437525 then 15394490820638 else 0
              else
                if k < 205445475 then
                  if k == 205438035 then 15394490811527 else 0
                else
                  if k == 205445475 then 17201375701205 else 0
            else
              if k < 205449555 then
                if k < 205446195 then
                  if k == 205445715 then 17186564439685 else 0
                else
                  if k == 205446195 then 17186564447276 else 0
              else
                if k < 207059625 then
                  if k == 205449555 then 17186565451241 else 0
                else
                  if k < 207321750 then
                    if k == 207059625 then 15394256121233 else 0
                  else
                    if k == 207321750 then 15394256121250 else 0
          else
            if k < 207452835 then
              if k < 207337830 then
                if k < 207322275 then
                  if k == 207321765 then 15394243982519 else 0
                else
                  if k == 207322275 then 15394243990888 else 0
              else
                if k < 207338085 then
                  if k == 207337830 then 15394488797517 else 0
                else
                  if k < 207338595 then
                    if k == 207338085 then 17186663580166 else 0
                  else
                    if k == 207338595 then 15394488788406 else 0
            else
              if k < 207518355 then
                if k < 207469155 then
                  if k == 207452835 then 15409199897114 else 0
                else
                  if k == 207469155 then 15409310165522 else 0
              else
                if k < 207534435 then
                  if k == 207518355 then 15394257141164 else 0
                else
                  if k < 207534675 then
                    if k == 207534435 then 17201375701210 else 0
                  else
                    if k == 207534675 then 17201498108328 else 0
        else
          if k < 208387155 then
            if k < 208370070 then
              if k < 207546675 then
                if k < 207542835 then
                  if k == 207535155 then 17201498107559 else 0
                else
                  if k == 207542835 then 17186564447274 else 0
              else
                if k < 208108185 then
                  if k == 207546675 then 17186565458833 else 0
                else
                  if k == 208108185 then 15394257150273 else 0
            else
              if k < 208370835 then
                if k < 208370325 then
                  if k == 208370070 then 15394246005639 else 0
                else
                  if k == 208370325 then 15394257141170 else 0
              else
                if k < 208386405 then
                  if k == 208370835 then 15394246014008 else 0
                else
                  if k < 208386645 then
                    if k == 208386405 then 17186664592486 else 0
                  else
                    if k == 208386645 then 15394490820637 else 0
          else
            if k < 208525875 then
              if k < 208517475 then
                if k < 208501395 then
                  if k == 208387155 then 15394490811526 else 0
                else
                  if k == 208501395 then 15394256121244 else 0
              else
                if k < 208517715 then
                  if k == 208517475 then 17201497096768 else 0
                else
                  if k < 208518195 then
                    if k == 208517715 then 17201374689650 else 0
                  else
                    if k == 208518195 then 17201497095999 else 0
            else
              if k < 208582995 then
                if k < 208566675 then
                  if k == 208525875 then 17186564447273 else 0
                else
                  if k == 208566675 then 15409201920234 else 0
              else
                if k < 208591155 then
                  if k == 208582995 then 15409313200202 else 0
                else
                  if k < 211253910 then
                    if k == 208591155 then 17201375708794 else 0
                  else
                    if k == 211253910 then 17186296366406 else 0
      else
        if k < 212565075 then
          if k < 211712595 then
            if k < 211516515 then
              if k < 211515750 then
                if k < 211254435 then
                  if k == 211253925 then 15394243982517 else 0
                else
                  if k == 211254435 then 15394243990886 else 0
              else
                if k < 211516005 then
                  if k == 211515750 then 15409299047479 else 0
                else
                  if k == 211516005 then 15409433584970 else 0
            else
              if k < 211647075 then
                if k < 211531365 then
                  if k == 211516515 then 15409299038368 else 0
                else
                  if k == 211531365 then 15394623317513 else 0
              else
                if k < 211662435 then
                  if k == 211647075 then 15409187758402 else 0
                else
                  if k < 211712355 then
                    if k == 211662435 then 15409444694634 else 0
                  else
                    if k == 211712355 then 17201375701208 else 0
          else
            if k < 212302230 then
              if k < 211727955 then
                if k < 211713075 then
                  if k == 211712595 then 17201498108330 else 0
                else
                  if k == 211713075 then 17201375708799 else 0
              else
                if k < 211736115 then
                  if k == 211727955 then 15394624337444 else 0
                else
                  if k < 211739955 then
                    if k == 211736115 then 17186686846034 else 0
                  else
                    if k == 211739955 then 17186687857593 else 0
            else
              if k < 212302995 then
                if k < 212302485 then
                  if k == 212302230 then 15394246005637 else 0
                else
                  if k == 212302485 then 17186297386326 else 0
              else
                if k < 212564325 then
                  if k == 212302995 then 15394246014006 else 0
                else
                  if k < 212564565 then
                    if k == 212564325 then 15409434597290 else 0
                  else
                    if k == 212564565 then 15409301070599 else 0
        else
          if k < 214399635 then
            if k < 212710995 then
              if k < 212695395 then
                if k < 212579925 then
                  if k == 212565075 then 15409301061488 else 0
                else
                  if k == 212579925 then 15394624346553 else 0
              else
                if k < 212695635 then
                  if k == 212695395 then 17201497096770 else 0
                else
                  if k < 212696115 then
                    if k == 212695635 then 17201374689648 else 0
                  else
                    if k == 212696115 then 17201374697239 else 0
            else
              if k < 212760915 then
                if k < 212719155 then
                  if k == 212710995 then 15394623317524 else 0
                else
                  if k == 212719155 then 17186686846033 else 0
              else
                if k < 212776275 then
                  if k == 212760915 then 15409190793082 else 0
                else
                  if k < 212784435 then
                    if k == 212776275 then 15409446717754 else 0
                  else
                    if k == 212784435 then 17201498107554 else 0
          else
            if k < 214792755 then
              if k < 214661715 then
                if k < 214661475 then
                  if k == 214399635 then 15394256121243 else 0
                else
                  if k == 214661475 then 15394525206091 else 0
              else
                if k < 214662195 then
                  if k == 214661715 then 15394524194531 else 0
                else
                  if k < 214677075 then
                    if k == 214662195 then 15394524202120 else 0
                  else
                    if k == 214677075 then 15394623317523 else 0
            else
              if k < 214858035 then
                if k < 214808115 then
                  if k == 214792755 then 15409334452075 else 0
                else
                  if k == 214808115 then 15409456850835 else 0
              else
                if k < 214873395 then
                  if k == 214858035 then 15409335463635 else 0
                else
                  if k < 214881075 then
                    if k == 214873395 then 15409457862395 else 0
                  else
                    if k == 214881075 then 15394524184632 else 0

def witness4_2 (k : Nat) : Nat :=
  if k < 212024517 then
    if k < 178674837 then
      if k < 174406857 then
        if k < 160849062 then
          if k < 157695177 then
            if k < 157629642 then
              if k == 157498572 then 15394233866933 else 0
            else
              if k < 157637802 then
                if k == 157629642 then 15394232855380 else 0
              else
                if k == 157637802 then 15394244000021 else 0
          else
            if k < 157707417 then
              if k < 157703337 then
                if k == 157695177 then 15394233866938 else 0
              else
                if k == 157703337 then 15586779265036 else 0
            else
              if k < 160840902 then
                if k == 157707417 then 15394246023137 else 0
              else
                if k == 160840902 then 17512220998418 else 0
        else
          if k < 161049702 then
            if k < 160853157 then
              if k < 160853142 then
                if k == 160849062 then 19659840778439 else 0
              else
                if k == 160853142 then 15394233866967 else 0
            else
              if k < 160853187 then
                if k == 160853157 then 15394232855413 else 0
              else
                if k == 160853187 then 15394233866950 else 0
          else
            if k < 173358282 then
              if k < 173227212 then
                if k == 161049702 then 17556785291697 else 0
              else
                if k == 173227212 then 15394232855373 else 0
            else
              if k < 173366442 then
                if k == 173358282 then 15394232855378 else 0
              else
                if k == 173366442 then 15394244000017 else 0
      else
        if k < 177626307 then
          if k < 177560742 then
            if k < 174480537 then
              if k < 174415017 then
                if k == 174406857 then 15557146616500 else 0
              else
                if k == 174415017 then 15394243990916 else 0
            else
              if k < 177552582 then
                if k == 174480537 then 15586779272621 else 0
              else
                if k == 177552582 then 17512220998420 else 0
          else
            if k < 177626262 then
              if k < 177618117 then
                if k == 177560742 then 15394243990919 else 0
              else
                if k == 177618117 then 19304262255140 else 0
            else
              if k < 177626277 then
                if k == 177626262 then 17201084362089 else 0
              else
                if k == 177626277 then 15394232855409 else 0
        else
          if k < 178601157 then
            if k < 177822822 then
              if k < 177630357 then
                if k == 177626307 then 15394232855392 else 0
              else
                if k == 177630357 then 17186286259199 else 0
            else
              if k < 177826917 then
                if k == 177822822 then 17556785291701 else 0
              else
                if k == 177826917 then 17556785282596 else 0
          else
            if k < 178609317 then
              if k < 178609302 then
                if k == 178601157 then 17512222009978 else 0
              else
                if k == 178609302 then 15394233866973 else 0
            else
              if k < 178609347 then
                if k == 178609317 then 15394232855407 else 0
              else
                if k == 178609347 then 15394232855390 else 0
    else
      if k < 211114662 then
        if k < 207830217 then
          if k < 204684492 then
            if k < 178875477 then
              if k < 178871397 then
                if k == 178674837 then 19674653051519 else 0
              else
                if k == 178871397 then 19674653051516 else 0
            else
              if k < 178936917 then
                if k == 178875477 then 19674653059101 else 0
              else
                if k == 178936917 then 17556787314817 else 0
          else
            if k < 206912682 then
              if k < 206781642 then
                if k == 204684492 then 15394232855372 else 0
              else
                if k == 206781642 then 15394232855376 else 0
            else
              if k < 206920362 then
                if k == 206912682 then 15586777249499 else 0
              else
                if k == 206920362 then 15394243982534 else 0
        else
          if k < 208034457 then
            if k < 207968937 then
              if k < 207961257 then
                if k == 207830217 then 15394233866936 else 0
              else
                if k == 207961257 then 15394232855395 else 0
            else
              if k < 208026777 then
                if k == 207968937 then 15394256121262 else 0
              else
                if k == 208026777 then 15586779272619 else 0
          else
            if k < 210975942 then
              if k < 208038297 then
                if k == 208034457 then 15586790399782 else 0
              else
                if k == 208038297 then 15394246005654 else 0
            else
              if k < 211106982 then
                if k == 210975942 then 15394355254136 else 0
              else
                if k == 211106982 then 15394232855398 else 0
      else
        if k < 211184277 then
          if k < 211180182 then
            if k < 211172517 then
              if k < 211172502 then
                if k == 211114662 then 15394377508463 else 0
              else
                if k == 211172502 then 15394233866962 else 0
            else
              if k < 211172547 then
                if k == 211172517 then 15394232855404 else 0
              else
                if k == 211172547 then 15394233866947 else 0
          else
            if k < 211180707 then
              if k < 211180197 then
                if k == 211180182 then 17186296366451 else 0
              else
                if k == 211180197 then 15394243982553 else 0
            else
              if k < 211184022 then
                if k == 211180707 then 15394243990930 else 0
              else
                if k == 211184022 then 17186286250828 else 0
        else
          if k < 211380582 then
            if k < 211369062 then
              if k < 211184787 then
                if k == 211184277 then 17186297386365 else 0
              else
                if k == 211184787 then 17186286259203 else 0
            else
              if k < 211376742 then
                if k == 211369062 then 15587022047019 else 0
              else
                if k == 211376742 then 15587033174183 else 0
          else
            if k < 211381347 then
              if k < 211380837 then
                if k == 211380582 then 17556785291708 else 0
              else
                if k == 211380837 then 17556919829205 else 0
            else
              if k < 211392102 then
                if k == 211381347 then 17556785282603 else 0
              else
                if k == 211392102 then 15394488780054 else 0
  else
    if k < 214252707 then
      if k < 212429157 then
        if k < 212228502 then
          if k < 212163222 then
            if k < 212155557 then
              if k < 212155542 then
                if k == 212024517 then 15394356265696 else 0
              else
                if k == 212155542 then 15394233866964 else 0
            else
              if k < 212155587 then
                if k == 212155557 then 15394232855402 else 0
              else
                if k == 212155587 then 15394232855387 else 0
          else
            if k < 212163747 then
              if k < 212163237 then
                if k == 212163222 then 17186296366445 else 0
              else
                if k == 212163237 then 17186284227708 else 0
            else
              if k < 212221077 then
                if k == 212163747 then 17186284236083 else 0
              else
                if k == 212221077 then 15394233866958 else 0
        else
          if k < 212417637 then
            if k < 212229267 then
              if k < 212228757 then
                if k == 212228502 then 15409056255633 else 0
              else
                if k == 212228757 then 17201107636331 else 0
            else
              if k < 212232597 then
                if k == 212229267 then 15409056264010 else 0
              else
                if k == 212232597 then 15394380543143 else 0
          else
            if k < 212425317 then
              if k < 212425062 then
                if k == 212417637 then 15394355254155 else 0
              else
                if k == 212425062 then 15587022047033 else 0
            else
              if k < 212425827 then
                if k == 212425317 then 17556919829211 else 0
              else
                if k == 212425827 then 15587022037930 else 0
      else
        if k < 212494677 then
          if k < 212483157 then
            if k < 212429907 then
              if k < 212429397 then
                if k == 212429157 then 17719833591091 else 0
              else
                if k == 212429397 then 15749936819713 else 0
            else
              if k < 212440677 then
                if k == 212429907 then 15749936810610 else 0
              else
                if k == 212440677 then 15394623317542 else 0
          else
            if k < 212490837 then
              if k < 212490597 then
                if k == 212483157 then 15587024070139 else 0
              else
                if k == 212490597 then 17556920841525 else 0
            else
              if k < 212491347 then
                if k == 212490837 then 17556787314828 else 0
              else
                if k == 212491347 then 17556787305723 else 0
        else
          if k < 214121637 then
            if k < 212510037 then
              if k < 212506197 then
                if k == 212494677 then 15587036208863 else 0
              else
                if k == 212506197 then 15587157596062 else 0
            else
              if k < 214121622 then
                if k == 212510037 then 15394490803174 else 0
              else
                if k == 214121622 then 15394233866961 else 0
          else
            if k < 214252182 then
              if k < 214121667 then
                if k == 214121637 then 15394232855401 else 0
              else
                if k == 214121667 then 15394232855386 else 0
            else
              if k < 214252197 then
                if k == 214252182 then 15409066371254 else 0
              else
                if k == 214252197 then 15409054232511 else 0
    else
      if k < 214579797 then
        if k < 214514277 then
          if k < 214318227 then
            if k < 214317462 then
              if k < 214260387 then
                if k == 214252707 then 15409054240888 else 0
              else
                if k == 214260387 then 15394389647184 else 0
            else
              if k < 214317717 then
                if k == 214317462 then 15409056255631 else 0
              else
                if k == 214317717 then 15409067391174 else 0
          else
            if k < 214329747 then
              if k < 214325907 then
                if k == 214318227 then 15409056264008 else 0
              else
                if k == 214325907 then 15394256121280 else 0
            else
              if k < 214514022 then
                if k == 214329747 then 15394391670304 else 0
              else
                if k == 214514022 then 15409299047511 else 0
        else
          if k < 214526547 then
            if k < 214522467 then
              if k < 214514787 then
                if k == 214514277 then 15409433585014 else 0
              else
                if k == 214514787 then 15409299038408 else 0
            else
              if k < 214526307 then
                if k == 214522467 then 15394377508477 else 0
              else
                if k == 214526307 then 19659877194612 else 0
          else
            if k < 214537827 then
              if k < 214527027 then
                if k == 214526547 then 19674686433015 else 0
              else
                if k == 214527027 then 19659877202194 else 0
            else
              if k < 214579557 then
                if k == 214537827 then 15394634444704 else 0
              else
                if k == 214579557 then 15409434597334 else 0
      else
        if k < 214710627 then
          if k < 214588467 then
            if k < 214587747 then
              if k < 214580307 then
                if k == 214579797 then 15409301070631 else 0
              else
                if k == 214580307 then 15409301061528 else 0
            else
              if k < 214587987 then
                if k == 214587747 then 19674687444575 else 0
              else
                if k == 214587987 then 19659876183052 else 0
          else
            if k < 214603347 then
              if k < 214591827 then
                if k == 214588467 then 19659876190634 else 0
              else
                if k == 214591827 then 15394380543157 else 0
            else
              if k < 214607187 then
                if k == 214603347 then 15394623317560 else 0
              else
                if k == 214607187 then 15394636467824 else 0
        else
          if k < 214722867 then
            if k < 214711347 then
              if k < 214710867 then
                if k == 214710627 then 17556821700286 else 0
              else
                if k == 214710867 then 17556820688726 else 0
            else
              if k < 214719027 then
                if k == 214711347 then 17556820696309 else 0
              else
                if k == 214719027 then 17556820696305 else 0
          else
            if k < 214738227 then
              if k < 214734387 then
                if k == 214722867 then 17556821707865 else 0
              else
                if k == 214734387 then 17556943095065 else 0
            else
              if k < 214745907 then
                if k == 214738227 then 17556944106625 else 0
              else
                if k == 214745907 then 15394524184655 else 0

def witness4 (t : Fin 3) (k : Nat) : Nat :=
  if t.val=0 then witness4_0 k else if t.val=1 then witness4_1 k else witness4_2 k

def matrix4 (k : Nat) : List Nat := tables4[k%76]!
def map4 (k : Nat) (i : Fin 11) : Fin 16 :=
  ⟨(k/76/11^i.val)%11, by have := Nat.mod_lt (k/76/11^i.val) (by decide : 0<11); omega⟩

def witnessOK4 (t : Fin 3) (r : RRows4) (w : WRows4) : Bool :=
  let k := witness4 t (key4 r w)
  let m := matrix4 k
  let p := map4 k
  decide ((List.finRange 11).map p).Nodup &&
  (List.finRange 11).all (fun i =>
    ((i.val<3 && (p i).val<3) || (i.val>=3 && i.val<7 && (p i).val>=3 && (p i).val<7) ||
      (i.val>=7 && (p i).val>=7 && (p i).val<11)) &&
    (List.finRange 11).all (fun j => !residualAdj4 t r w i j || digit m (p i) (p j) != 0))

def check4 (t : Fin 3) : Bool :=
  (rowsR4 t).all (fun r => (rowsW4 t).all (fun w => !cleanValid4 t r w || witnessOK4 t r w))

end Main7A2.Collab.OneTwoCertificates
#print axioms Main7A2.Collab.OneTwoCertificates.four_case_edge_counts
