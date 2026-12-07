import Main7A2.CollabOneTwoZeroClosed
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Main7A2.Collab.OneTwoCertificates
def cleanValid2 (x y z : Fin 16) (c : Fin 64) : Bool :=
  (List.finRange 4).all (fun j => countTrue (fun i => rcBit x y z i j)+countTrue (ccBit c j)==2)
def witness2 (k : Nat) : Nat :=
  if k < 87583 then
    if k < 29405 then
      if k < 22206 then
        if k < 15725 then
          if k < 12126 then
            if k < 8046 then
              if k == 7926 then 2099187 else 0
            else
              if k < 11766 then
                if k == 8046 then 2093013 else 0
              else
                if k == 11766 then 2012751 else 0
          else
            if k < 14046 then
              if k < 13806 then
                if k == 12126 then 1963359 else 0
              else
                if k == 13806 then 1994229 else 0
            else
              if k < 15605 then
                if k == 14046 then 1951011 else 0
              else
                if k == 15605 then 1710351 else 0
        else
          if k < 16203 then
            if k < 15965 then
              if k < 15843 then
                if k == 15725 then 1691829 else 0
              else
                if k == 15843 then 1605429 else 0
            else
              if k < 16083 then
                if k == 15965 then 1605393 else 0
              else
                if k == 16083 then 1691865 else 0
          else
            if k < 20286 then
              if k < 19446 then
                if k == 16203 then 1710387 else 0
              else
                if k == 19446 then 1710225 else 0
            else
              if k < 21486 then
                if k == 20286 then 1358307 else 0
              else
                if k == 21486 then 1691703 else 0
      else
        if k < 26046 then
          if k < 24125 then
            if k < 23405 then
              if k < 23285 then
                if k == 22206 then 1345959 else 0
              else
                if k == 23285 then 2012877 else 0
            else
              if k < 23523 then
                if k == 23405 then 1994355 else 0
              else
                if k == 23523 then 1302903 else 0
          else
            if k < 24363 then
              if k < 24243 then
                if k == 24125 then 1302867 else 0
              else
                if k == 24243 then 1994391 else 0
            else
              if k < 25566 then
                if k == 24363 then 2012913 else 0
              else
                if k == 25566 then 1605267 else 0
        else
          if k < 27965 then
            if k < 27485 then
              if k < 27125 then
                if k == 26046 then 1302741 else 0
              else
                if k == 27125 then 2099313 else 0
            else
              if k < 27603 then
                if k == 27485 then 1951137 else 0
              else
                if k == 27603 then 1346121 else 0
          else
            if k < 28443 then
              if k < 28083 then
                if k == 27965 then 1346085 else 0
              else
                if k == 28083 then 1951173 else 0
            else
              if k < 29165 then
                if k == 28443 then 2099349 else 0
              else
                if k == 29165 then 2093139 else 0
    else
      if k < 58191 then
        if k < 46311 then
          if k < 30363 then
            if k < 29885 then
              if k < 29643 then
                if k == 29405 then 1963485 else 0
              else
                if k == 29643 then 1358469 else 0
            else
              if k < 30123 then
                if k == 29885 then 1358433 else 0
              else
                if k == 30123 then 1963521 else 0
          else
            if k < 44391 then
              if k < 40551 then
                if k == 30363 then 2093175 else 0
              else
                if k == 40551 then 1303012 else 0
            else
              if k < 44631 then
                if k == 44391 then 1611605 else 0
              else
                if k == 44631 then 1611569 else 0
        else
          if k < 53991 then
            if k < 52071 then
              if k < 46671 then
                if k == 46311 then 1605431 else 0
              else
                if k == 46671 then 1605395 else 0
            else
              if k < 52791 then
                if k == 52071 then 1309079 else 0
              else
                if k == 52791 then 1309043 else 0
          else
            if k < 57831 then
              if k < 54831 then
                if k == 53991 then 1302905 else 0
              else
                if k == 54831 then 1302869 else 0
            else
              if k < 58071 then
                if k == 57831 then 1302760 else 0
              else
                if k == 58071 then 1611443 else 0
      else
        if k < 79183 then
          if k < 73063 then
            if k < 58671 then
              if k < 58551 then
                if k == 58191 then 1605269 else 0
              else
                if k == 58551 then 1308917 else 0
            else
              if k < 58911 then
                if k == 58671 then 1302743 else 0
              else
                if k == 58911 then 1302742 else 0
          else
            if k < 77143 then
              if k < 73303 then
                if k == 73063 then 1741223 else 0
              else
                if k == 73303 then 1741259 else 0
            else
              if k < 79063 then
                if k == 77143 then 1346230 else 0
              else
                if k == 79063 then 1691867 else 0
        else
          if k < 86743 then
            if k < 85303 then
              if k < 84823 then
                if k == 79183 then 1691831 else 0
              else
                if k == 84823 then 1395515 else 0
            else
              if k < 86503 then
                if k == 85303 then 1395479 else 0
              else
                if k == 86503 then 1741097 else 0
          else
            if k < 87223 then
              if k < 86863 then
                if k == 86743 then 1345978 else 0
              else
                if k == 86863 then 1691705 else 0
            else
              if k < 87343 then
                if k == 87223 then 1395353 else 0
              else
                if k == 87343 then 1345960 else 0
  else
    if k < 287183 then
      if k < 152367 then
        if k < 143847 then
          if k < 138087 then
            if k < 90583 then
              if k == 87583 then 1345961 else 0
            else
              if k < 91423 then
                if k == 90583 then 1346123 else 0
              else
                if k == 91423 then 1346087 else 0
          else
            if k < 142167 then
              if k < 138807 then
                if k == 138087 then 2346275 else 0
              else
                if k == 138807 then 2346311 else 0
            else
              if k < 142647 then
                if k == 142167 then 2303057 else 0
              else
                if k == 142647 then 2303093 else 0
        else
          if k < 144687 then
            if k < 144207 then
              if k < 144087 then
                if k == 143847 then 2346149 else 0
              else
                if k == 144087 then 2302931 else 0
            else
              if k < 144567 then
                if k == 144207 then 1951012 else 0
              else
                if k == 144567 then 1951030 else 0
          else
            if k < 150327 then
              if k < 144927 then
                if k == 144687 then 1994231 else 0
              else
                if k == 144927 then 1951013 else 0
            else
              if k < 152247 then
                if k == 150327 then 1951282 else 0
              else
                if k == 152247 then 1994393 else 0
      else
        if k < 281063 then
          if k < 269903 then
            if k < 156447 then
              if k < 156087 then
                if k == 152367 then 1994357 else 0
              else
                if k == 156087 then 1951175 else 0
            else
              if k < 269543 then
                if k == 156447 then 1951139 else 0
              else
                if k == 269543 then 1753571 else 0
          else
            if k < 273743 then
              if k < 273623 then
                if k == 269903 then 1753607 else 0
              else
                if k == 273623 then 1710353 else 0
            else
              if k < 275663 then
                if k == 273743 then 1710389 else 0
              else
                if k == 275663 then 1358578 else 0
        else
          if k < 281903 then
            if k < 281423 then
              if k < 281303 then
                if k == 281063 then 1753445 else 0
              else
                if k == 281303 then 1710227 else 0
            else
              if k < 281783 then
                if k == 281423 then 1358326 else 0
              else
                if k == 281783 then 1358308 else 0
          else
            if k < 283343 then
              if k < 282143 then
                if k == 281903 then 1401527 else 0
              else
                if k == 282143 then 1358309 else 0
            else
              if k < 283823 then
                if k == 283343 then 1401689 else 0
              else
                if k == 283823 then 1401653 else 0
    else
      if k < 549535 then
        if k < 535855 then
          if k < 535015 then
            if k < 531175 then
              if k < 287903 then
                if k == 287183 then 1358471 else 0
              else
                if k == 287903 then 1358435 else 0
            else
              if k < 532015 then
                if k == 531175 then 2358623 else 0
              else
                if k == 532015 then 2358659 else 0
          else
            if k < 535375 then
              if k < 535255 then
                if k == 535015 then 2358497 else 0
              else
                if k == 535255 then 1963360 else 0
            else
              if k < 535735 then
                if k == 535375 then 2309105 else 0
              else
                if k == 535735 then 2012753 else 0
        else
          if k < 543415 then
            if k < 537295 then
              if k < 536095 then
                if k == 535855 then 1963378 else 0
              else
                if k == 536095 then 1963361 else 0
            else
              if k < 537775 then
                if k == 537295 then 2309231 else 0
              else
                if k == 537775 then 2309267 else 0
          else
            if k < 545455 then
              if k < 543535 then
                if k == 543415 then 2012879 else 0
              else
                if k == 543535 then 2012915 else 0
            else
              if k < 549295 then
                if k == 545455 then 1963630 else 0
              else
                if k == 549295 then 1963523 else 0
      else
        if k < 1060127 then
          if k < 1055927 then
            if k < 1055447 then
              if k < 1055207 then
                if k == 549535 then 1963487 else 0
              else
                if k == 1055207 then 2093014 else 0
            else
              if k < 1055567 then
                if k == 1055447 then 2401715 else 0
              else
                if k == 1055567 then 2395541 else 0
          else
            if k < 1056287 then
              if k < 1056047 then
                if k == 1055927 then 2099189 else 0
              else
                if k == 1056047 then 2093015 else 0
            else
              if k < 1059287 then
                if k == 1056287 then 2093032 else 0
              else
                if k == 1059287 then 2401841 else 0
        else
          if k < 1067807 then
            if k < 1062047 then
              if k < 1061327 then
                if k == 1060127 then 2401877 else 0
              else
                if k == 1061327 then 2395667 else 0
            else
              if k < 1067447 then
                if k == 1062047 then 2395703 else 0
              else
                if k == 1067447 then 2099315 else 0
          else
            if k < 1069727 then
              if k < 1069487 then
                if k == 1067807 then 2099351 else 0
              else
                if k == 1069487 then 2093141 else 0
            else
              if k < 1073567 then
                if k == 1069727 then 2093177 else 0
              else
                if k == 1073567 then 2093284 else 0
def matrix2 (k : Nat) : List Nat := tables2[k%3]!
def map2 (k : Nat) (i : Fin 7) : Fin 16 :=
  ⟨(k/3/7^i.val)%7,by have := Nat.mod_lt (k/3/7^i.val) (by decide : 0<7); omega⟩
def witnessOK2 (r : Fin 8) (x y z : Fin 16) (c : Fin 64) : Bool :=
  let k := witness2 (key0 r x y z c)
  let m := matrix2 k
  let p := map2 k
  decide ((List.finRange 7).map p).Nodup &&
  (List.finRange 7).all (fun i =>
    ((i.val<3 && (p i).val<3) || (i.val>=3 && (p i).val>=3 && (p i).val<7)) &&
    (List.finRange 7).all (fun j => !residualAdj0 r x y z c i j || digit m (p i) (p j) != 0))
def check2 (r : Fin 8) : Bool :=
  (rowChoices r 0).all (fun x => (rowChoices r 1).all (fun y =>
    (rowChoices r 2).all (fun z => (List.finRange 64).all (fun c =>
      !cleanValid2 x y z c || witnessOK2 r x y z c))))
theorem check2_0 : check2 0=true := by decide
theorem check2_1 : check2 1=true := by decide
theorem check2_2 : check2 2=true := by decide
theorem check2_3 : check2 3=true := by decide
theorem check2_4 : check2 4=true := by decide
theorem check2_5 : check2 5=true := by decide
theorem check2_6 : check2 6=true := by decide
theorem check2_7 : check2 7=true := by decide
theorem check2_all (r : Fin 8) : check2 r=true := by
  fin_cases r
  · exact check2_0
  · exact check2_1
  · exact check2_2
  · exact check2_3
  · exact check2_4
  · exact check2_5
  · exact check2_6
  · exact check2_7
theorem two_code_covered (r : Fin 8) (x y z : Fin 16) (c : Fin 64)
    (hx : x∈rowChoices r 0) (hy : y∈rowChoices r 1) (hz : z∈rowChoices r 2)
    (hc : cleanValid2 x y z c=true) : witnessOK2 r x y z c=true := by
  have h := check2_all r
  unfold check2 at h
  have h1 := List.all_eq_true.mp h x hx
  have h2 := List.all_eq_true.mp h1 y hy
  have h3 := List.all_eq_true.mp h2 z hz
  have h4 := List.all_eq_true.mp h3 c (by simp)
  simpa [hc] using h4
end Main7A2.Collab.OneTwoCertificates
#print axioms Main7A2.Collab.OneTwoCertificates.two_code_covered
