import Main7A2.CollabOneTwoResidualRows
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Main7A2.Collab.OneTwoCertificates
open Finset

/-- Bits of a simple graph on three and four vertices. -/
def rrBit (r : Fin 8) (i j : Fin 3) : Bool :=
  if i=j then false else r.val.testBit (if min i.val j.val=0 then max i.val j.val-1 else 2)
def ccBit (c : Fin 64) (i j : Fin 4) : Bool :=
  if i=j then false else c.val.testBit (if min i.val j.val=0 then max i.val j.val-1
    else if min i.val j.val=1 then max i.val j.val+1 else 5)
def rcBit (x y z : Fin 16) (i : Fin 3) (j : Fin 4) : Bool :=
  (if i.val=0 then x.val else if i.val=1 then y.val else z.val).testBit j.val
def countTrue {n : Nat} (f : Fin n → Bool) : Nat :=
  ((List.finRange n).filter f).length
def rowChoices (r : Fin 8) (i : Fin 3) : List (Fin 16) :=
  (List.finRange 16).filter (fun a => countTrue (rrBit r i)+countTrue (fun j : Fin 4 => a.val.testBit j.val)==4)
def cleanValid (x y z : Fin 16) (c : Fin 64) : Bool :=
  (List.finRange 4).all (fun j => countTrue (fun i => rcBit x y z i j)+countTrue (ccBit c j)==4)
def key0 (r : Fin 8) (x y z : Fin 16) (c : Fin 64) : Nat :=
  r.val+8*(x.val+16*(y.val+16*(z.val+16*c.val)))
/-- Explicit relabeling witnesses, indexed by the 21-bit residual code.
These data are not trusted: check0 checks all admissible codes below. -/
def witness0 (k : Nat) : Nat :=
  if k < 1498685 then
    if k < 1002486 then
      if k < 784171 then
        if k < 521939 then
          if k < 490993 then
            if k < 456682 then
              if k < 425976 then
                if k < 260082 then
                  if k == 259964 then 3908224 else 0
                else
                  if k < 262001 then
                    if k == 260082 then 3908278 else 0
                  else
                    if k == 262001 then 3909034 else 0
              else
                if k < 454642 then
                  if k < 454524 then
                    if k == 425976 then 5853033 else 0
                  else
                    if k == 454524 then 3926747 else 0
                else
                  if k < 456444 then
                    if k == 454642 then 3926801 else 0
                  else
                    if k == 456444 then 4815803 else 0
            else
              if k < 483196 then
                if k < 458481 then
                  if k == 456682 then 4815857 else 0
                else
                  if k < 458601 then
                    if k == 458481 then 3927557 else 0
                  else
                    if k == 458601 then 4816613 else 0
              else
                if k < 488956 then
                  if k < 483314 then
                    if k == 483196 then 4186055 else 0
                  else
                    if k == 483314 then 4186109 else 0
                else
                  if k < 489434 then
                    if k == 488956 then 5075111 else 0
                  else
                    if k == 489434 then 5075165 else 0
          else
            if k < 517622 then
              if k < 513782 then
                if k < 491353 then
                  if k == 490993 then 4186865 else 0
                else
                  if k < 511862 then
                    if k == 491353 then 5075921 else 0
                  else
                    if k == 511862 then 4074925 else 0
              else
                if k < 515701 then
                  if k < 513902 then
                    if k == 513782 then 4037934 else 0
                  else
                    if k == 513902 then 4037880 else 0
                else
                  if k < 515939 then
                    if k == 515701 then 3909036 else 0
                  else
                    if k == 515939 then 3909090 else 0
            else
              if k < 521461 then
                if k < 519541 then
                  if k < 517982 then
                    if k == 517622 then 3908280 else 0
                  else
                    if k == 517982 then 3908226 else 0
                else
                  if k < 520019 then
                    if k == 519541 then 4038690 else 0
                  else
                    if k == 520019 then 4038744 else 0
              else
                if k < 521699 then
                  if k < 521581 then
                    if k == 521461 then 4075303 else 0
                  else
                    if k == 521581 then 4038258 else 0
                else
                  if k < 521821 then
                    if k == 521699 then 3908712 else 0
                  else
                    if k == 521821 then 3908604 else 0
        else
          if k < 753465 then
            if k < 655089 then
              if k < 651132 then
                if k < 522059 then
                  if k == 521939 then 4038366 else 0
                else
                  if k < 622584 then
                    if k == 522059 then 4075411 else 0
                  else
                    if k == 622584 then 4037877 else 0
              else
                if k < 653052 then
                  if k < 651250 then
                    if k == 651132 then 4834325 else 0
                  else
                    if k == 651250 then 4834379 else 0
                else
                  if k < 653290 then
                    if k == 653052 then 3908225 else 0
                  else
                    if k == 653290 then 3908279 else 0
            else
              if k < 737266 then
                if k < 655209 then
                  if k == 655089 then 4835135 else 0
                else
                  if k < 737148 then
                    if k == 655209 then 3909035 else 0
                  else
                    if k == 737148 then 6908789 else 0
              else
                if k < 751546 then
                  if k < 750588 then
                    if k == 737266 then 6908843 else 0
                  else
                    if k == 750588 then 5982689 else 0
                else
                  if k < 752625 then
                    if k == 751546 then 5982743 else 0
                  else
                    if k == 752625 then 6909599 else 0
          else
            if k < 780094 then
              if k < 767854 then
                if k < 765814 then
                  if k == 753465 then 5983499 else 0
                else
                  if k < 767734 then
                    if k == 765814 then 5890081 else 0
                  else
                    if k == 767734 then 5853090 else 0
              else
                if k < 769891 then
                  if k < 769653 then
                    if k == 767854 then 5853036 else 0
                  else
                    if k == 769653 then 4816614 else 0
                else
                  if k < 779254 then
                    if k == 769891 then 4816668 else 0
                  else
                    if k == 779254 then 4815858 else 0
            else
              if k < 783213 then
                if k < 782131 then
                  if k < 781173 then
                    if k == 780094 then 4815804 else 0
                  else
                    if k == 781173 then 5853846 else 0
                else
                  if k < 783093 then
                    if k == 782131 then 5853900 else 0
                  else
                    if k == 783093 then 5890459 else 0
              else
                if k < 783933 then
                  if k < 783331 then
                    if k == 783213 then 5853414 else 0
                  else
                    if k == 783331 then 4816290 else 0
                else
                  if k < 784051 then
                    if k == 783933 then 4816182 else 0
                  else
                    if k == 784051 then 5853522 else 0
      else
        if k < 949225 then
          if k < 909027 then
            if k < 880602 then
              if k < 851689 then
                if k < 847612 then
                  if k == 784171 then 5890567 else 0
                else
                  if k < 847850 then
                    if k == 847612 then 3926746 else 0
                  else
                    if k == 847850 then 3926800 else 0
              else
                if k < 876522 then
                  if k < 876284 then
                    if k == 851689 then 3927556 else 0
                  else
                    if k == 876284 then 4204577 else 0
                else
                  if k < 880124 then
                    if k == 876522 then 4204631 else 0
                  else
                    if k == 880124 then 5130677 else 0
            else
              if k < 904950 then
                if k < 884201 then
                  if k == 880602 then 5130731 else 0
                else
                  if k < 884441 then
                    if k == 884201 then 4205387 else 0
                  else
                    if k == 884441 then 5131487 else 0
              else
                if k < 906990 then
                  if k < 905070 then
                    if k == 904950 then 4074924 else 0
                  else
                    if k == 905070 then 4074978 else 0
                else
                  if k < 908909 then
                    if k == 906990 then 4037881 else 0
                  else
                    if k == 908909 then 3927558 else 0
          else
            if k < 913107 then
              if k < 912629 then
                if k < 910830 then
                  if k == 909027 then 3927612 else 0
                else
                  if k < 911070 then
                    if k == 910830 then 3926802 else 0
                  else
                    if k == 911070 then 3926748 else 0
              else
                if k < 912867 then
                  if k < 912749 then
                    if k == 912629 then 4075302 else 0
                  else
                    if k == 912749 then 4038259 else 0
                else
                  if k < 912989 then
                    if k == 912867 then 3927234 else 0
                  else
                    if k == 912989 then 3927126 else 0
            else
              if k < 933628 then
                if k < 914669 then
                  if k < 913227 then
                    if k == 913107 then 4038367 else 0
                  else
                    if k == 913227 then 4075410 else 0
                else
                  if k < 915147 then
                    if k == 914669 then 4075734 else 0
                  else
                    if k == 915147 then 4075788 else 0
              else
                if k < 945148 then
                  if k < 933866 then
                    if k == 933628 then 6927311 else 0
                  else
                    if k == 933866 then 6927365 else 0
                else
                  if k < 946106 then
                    if k == 945148 then 6038255 else 0
                  else
                    if k == 946106 then 6038309 else 0
        else
          if k < 978731 then
            if k < 975854 then
              if k < 962414 then
                if k < 949945 then
                  if k == 949225 then 6928121 else 0
                else
                  if k < 962294 then
                    if k == 949945 then 6039065 else 0
                  else
                    if k == 962294 then 5890080 else 0
              else
                if k < 966253 then
                  if k < 964334 then
                    if k == 962414 then 5890134 else 0
                  else
                    if k == 964334 then 5853037 else 0
                else
                  if k < 966371 then
                    if k == 966253 then 4835136 else 0
                  else
                    if k == 966371 then 4835190 else 0
            else
              if k < 977773 then
                if k < 976574 then
                  if k == 975854 then 4834380 else 0
                else
                  if k < 977653 then
                    if k == 976574 then 4834326 else 0
                  else
                    if k == 977653 then 5890458 else 0
              else
                if k < 978493 then
                  if k < 977891 then
                    if k == 977773 then 5853415 else 0
                  else
                    if k == 977891 then 4834812 else 0
                else
                  if k < 978611 then
                    if k == 978493 then 4834704 else 0
                  else
                    if k == 978611 then 5853523 else 0
          else
            if k < 996846 then
              if k < 990966 then
                if k < 979693 then
                  if k == 978731 then 5890566 else 0
                else
                  if k < 980651 then
                    if k == 979693 then 5890890 else 0
                  else
                    if k == 980651 then 5890944 else 0
              else
                if k < 994806 then
                  if k < 991086 then
                    if k == 990966 then 6297567 else 0
                  else
                    if k == 991086 then 6279045 else 0
                else
                  if k < 995166 then
                    if k == 994806 then 6038258 else 0
                  else
                    if k == 995166 then 6927314 else 0
            else
              if k < 998883 then
                if k < 998645 then
                  if k < 997086 then
                    if k == 996846 then 5982692 else 0
                  else
                    if k == 997086 then 6908792 else 0
                else
                  if k < 998765 then
                    if k == 998645 then 5131058 else 0
                  else
                    if k == 998765 then 5075492 else 0
              else
                if k < 999123 then
                  if k < 999005 then
                    if k == 998883 then 4816293 else 0
                  else
                    if k == 999005 then 4816185 else 0
                else
                  if k < 999243 then
                    if k == 999123 then 5075600 else 0
                  else
                    if k == 999243 then 5131166 else 0
    else
      if k < 1300286 then
        if k < 1035111 then
          if k < 1010643 then
            if k < 1007165 then
              if k < 1005246 then
                if k < 1003326 then
                  if k == 1002486 then 5130680 else 0
                else
                  if k < 1004526 then
                    if k == 1003326 then 4204580 else 0
                  else
                    if k == 1004526 then 5075114 else 0
              else
                if k < 1006445 then
                  if k < 1006325 then
                    if k == 1005246 then 4186058 else 0
                  else
                    if k == 1006325 then 6038636 else 0
                else
                  if k < 1006563 then
                    if k == 1006445 then 5983070 else 0
                  else
                    if k == 1006563 then 3908715 else 0
            else
              if k < 1008606 then
                if k < 1007283 then
                  if k == 1007165 then 3908607 else 0
                else
                  if k < 1007403 then
                    if k == 1007283 then 5983178 else 0
                  else
                    if k == 1007403 then 6038744 else 0
              else
                if k < 1010165 then
                  if k < 1009086 then
                    if k == 1008606 then 4815807 else 0
                  else
                    if k == 1009086 then 3908229 else 0
                else
                  if k < 1010525 then
                    if k == 1010165 then 6297945 else 0
                  else
                    if k == 1010525 then 6909170 else 0
          else
            if k < 1012925 then
              if k < 1011483 then
                if k < 1011005 then
                  if k == 1010643 then 4186544 else 0
                else
                  if k < 1011123 then
                    if k == 1011005 then 4186436 else 0
                  else
                    if k == 1011123 then 6909278 else 0
              else
                if k < 1012445 then
                  if k < 1012205 then
                    if k == 1011483 then 6298053 else 0
                  else
                    if k == 1012205 then 6279423 else 0
                else
                  if k < 1012683 then
                    if k == 1012445 then 6927692 else 0
                  else
                    if k == 1012683 then 4205066 else 0
            else
              if k < 1027431 then
                if k < 1013403 then
                  if k < 1013163 then
                    if k == 1012925 then 4204958 else 0
                  else
                    if k == 1013163 then 6927800 else 0
                else
                  if k < 1023591 then
                    if k == 1013403 then 6279531 else 0
                  else
                    if k == 1023591 then 3909040 else 0
              else
                if k < 1029351 then
                  if k < 1027671 then
                    if k == 1027431 then 4834817 else 0
                  else
                    if k == 1027671 then 4834709 else 0
                else
                  if k < 1029711 then
                    if k == 1029351 then 4816295 else 0
                  else
                    if k == 1029711 then 4816187 else 0
        else
          if k < 1177562 then
            if k < 1041591 then
              if k < 1037871 then
                if k < 1035831 then
                  if k == 1035111 then 3927239 else 0
                else
                  if k < 1037031 then
                    if k == 1035831 then 3927131 else 0
                  else
                    if k == 1037031 then 3908717 else 0
              else
                if k < 1041111 then
                  if k < 1040871 then
                    if k == 1037871 then 3908609 else 0
                  else
                    if k == 1040871 then 3908284 else 0
                else
                  if k < 1041231 then
                    if k == 1041111 then 4834331 else 0
                  else
                    if k == 1041231 then 4815809 else 0
            else
              if k < 1114104 then
                if k < 1041711 then
                  if k == 1041591 then 3926753 else 0
                else
                  if k < 1041951 then
                    if k == 1041711 then 3908231 else 0
                  else
                    if k == 1041951 then 3908230 else 0
              else
                if k < 1171442 then
                  if k < 1171324 then
                    if k == 1114104 then 3908223 else 0
                  else
                    if k == 1171324 then 5223287 else 0
                else
                  if k < 1177084 then
                    if k == 1171442 then 5223341 else 0
                  else
                    if k == 1177084 then 4037879 else 0
          else
            if k < 1244145 then
              if k < 1228668 then
                if k < 1179121 then
                  if k == 1177562 then 4037933 else 0
                else
                  if k < 1179481 then
                    if k == 1179121 then 5224097 else 0
                  else
                    if k == 1179481 then 4038689 else 0
              else
                if k < 1242108 then
                  if k < 1228786 then
                    if k == 1228668 then 7038443 else 0
                  else
                    if k == 1228786 then 7038497 else 0
                else
                  if k < 1243066 then
                    if k == 1242108 then 5853035 else 0
                  else
                    if k == 1243066 then 5853089 else 0
            else
              if k < 1292126 then
                if k < 1286006 then
                  if k < 1244985 then
                    if k == 1244145 then 7039253 else 0
                  else
                    if k == 1244985 then 5853845 else 0
                else
                  if k < 1291766 then
                    if k == 1286006 then 6279043 else 0
                  else
                    if k == 1291766 then 5982744 else 0
              else
                if k < 1294163 then
                  if k < 1293685 then
                    if k == 1292126 then 5982690 else 0
                  else
                    if k == 1293685 then 5075922 else 0
                else
                  if k < 1299446 then
                    if k == 1294163 then 5075976 else 0
                  else
                    if k == 1299446 then 5075166 else 0
      else
        if k < 1437021 then
          if k < 1375961 then
            if k < 1308083 then
              if k < 1307125 then
                if k < 1301365 then
                  if k == 1300286 then 5075112 else 0
                else
                  if k < 1302323 then
                    if k == 1301365 then 5983500 else 0
                  else
                    if k == 1302323 then 5983554 else 0
              else
                if k < 1307603 then
                  if k < 1307485 then
                    if k == 1307125 then 6279421 else 0
                  else
                    if k == 1307485 then 5983068 else 0
                else
                  if k < 1307965 then
                    if k == 1307603 then 5075598 else 0
                  else
                    if k == 1307965 then 5075490 else 0
            else
              if k < 1368042 then
                if k < 1308443 then
                  if k == 1308083 then 5983176 else 0
                else
                  if k < 1367804 then
                    if k == 1308443 then 6279529 else 0
                  else
                    if k == 1367804 then 5260331 else 0
              else
                if k < 1372122 then
                  if k < 1371644 then
                    if k == 1368042 then 5260385 else 0
                  else
                    if k == 1371644 then 4074923 else 0
                else
                  if k < 1375721 then
                    if k == 1372122 then 4074977 else 0
                  else
                    if k == 1375721 then 5261141 else 0
          else
            if k < 1431262 then
              if k < 1408473 then
                if k < 1400316 then
                  if k == 1375961 then 4075733 else 0
                else
                  if k < 1400794 then
                    if k == 1400316 then 4186054 else 0
                  else
                    if k == 1400794 then 4186108 else 0
              else
                if k < 1429342 then
                  if k < 1428982 then
                    if k == 1408473 then 4186864 else 0
                  else
                    if k == 1428982 then 4204578 else 0
                else
                  if k < 1431022 then
                    if k == 1429342 then 4204632 else 0
                  else
                    if k == 1431022 then 4186056 else 0
            else
              if k < 1433181 then
                if k < 1432941 then
                  if k < 1432821 then
                    if k == 1431262 then 4186110 else 0
                  else
                    if k == 1432821 then 4204956 else 0
                else
                  if k < 1433059 then
                    if k == 1432941 then 4186434 else 0
                  else
                    if k == 1433059 then 3908713 else 0
              else
                if k < 1433419 then
                  if k < 1433299 then
                    if k == 1433181 then 3908605 else 0
                  else
                    if k == 1433299 then 4186542 else 0
                else
                  if k < 1435102 then
                    if k == 1433419 then 4205064 else 0
                  else
                    if k == 1435102 then 3908227 else 0
        else
          if k < 1488366 then
            if k < 1466298 then
              if k < 1439179 then
                if k < 1437139 then
                  if k == 1437021 then 4186866 else 0
                else
                  if k < 1438941 then
                    if k == 1437139 then 4186920 else 0
                  else
                    if k == 1438941 then 4205388 else 0
              else
                if k < 1458138 then
                  if k < 1457660 then
                    if k == 1439179 then 4205442 else 0
                  else
                    if k == 1457660 then 7186619 else 0
                else
                  if k < 1465340 then
                    if k == 1458138 then 7186673 else 0
                  else
                    if k == 1465340 then 6297563 else 0
            else
              if k < 1482486 then
                if k < 1473497 then
                  if k == 1466298 then 6297617 else 0
                else
                  if k < 1473977 then
                    if k == 1473497 then 7187429 else 0
                  else
                    if k == 1473977 then 6298373 else 0
              else
                if k < 1486326 then
                  if k < 1482606 then
                    if k == 1482486 then 6297566 else 0
                  else
                    if k == 1482606 then 7186622 else 0
                else
                  if k < 1486686 then
                    if k == 1486326 then 6038259 else 0
                  else
                    if k == 1486686 then 5890083 else 0
          else
            if k < 1490763 then
              if k < 1490285 then
                if k < 1488606 then
                  if k == 1488366 then 7038446 else 0
                else
                  if k < 1490165 then
                    if k == 1488606 then 5853038 else 0
                  else
                    if k == 1490165 then 5260712 else 0
              else
                if k < 1490525 then
                  if k < 1490403 then
                    if k == 1490285 then 5075493 else 0
                  else
                    if k == 1490403 then 4816292 else 0
                else
                  if k < 1490643 then
                    if k == 1490525 then 4816184 else 0
                  else
                    if k == 1490643 then 5075601 else 0
            else
              if k < 1496766 then
                if k < 1494846 then
                  if k < 1494006 then
                    if k == 1490763 then 5260820 else 0
                  else
                    if k == 1494006 then 5260334 else 0
                else
                  if k < 1496046 then
                    if k == 1494846 then 4074926 else 0
                  else
                    if k == 1496046 then 5075115 else 0
              else
                if k < 1497965 then
                  if k < 1497845 then
                    if k == 1496766 then 4037883 else 0
                  else
                    if k == 1497845 then 6038637 else 0
                else
                  if k < 1498083 then
                    if k == 1497965 then 7038824 else 0
                  else
                    if k == 1498083 then 3927236 else 0
  else
    if k < 1783230 then
      if k < 1670585 then
        if k < 1531675 then
          if k < 1504445 then
            if k < 1502163 then
              if k < 1500126 then
                if k < 1498803 then
                  if k == 1498685 then 3927128 else 0
                else
                  if k < 1498923 then
                    if k == 1498803 then 7038932 else 0
                  else
                    if k == 1498923 then 6038745 else 0
              else
                if k < 1501685 then
                  if k < 1500606 then
                    if k == 1500126 then 4815806 else 0
                  else
                    if k == 1500606 then 3926750 else 0
                else
                  if k < 1502045 then
                    if k == 1501685 then 6297944 else 0
                  else
                    if k == 1502045 then 5853416 else 0
            else
              if k < 1503003 then
                if k < 1502525 then
                  if k == 1502163 then 4038369 else 0
                else
                  if k < 1502643 then
                    if k == 1502525 then 4038261 else 0
                  else
                    if k == 1502643 then 5853524 else 0
              else
                if k < 1503965 then
                  if k < 1503725 then
                    if k == 1503003 then 6298052 else 0
                  else
                    if k == 1503725 then 7187000 else 0
                else
                  if k < 1504203 then
                    if k == 1503965 then 5890461 else 0
                  else
                    if k == 1504203 then 4075412 else 0
          else
            if k < 1523155 then
              if k < 1514998 then
                if k < 1504683 then
                  if k == 1504445 then 4075304 else 0
                else
                  if k < 1504923 then
                    if k == 1504683 then 5890569 else 0
                  else
                    if k == 1504923 then 7187108 else 0
              else
                if k < 1521118 then
                  if k < 1515358 then
                    if k == 1514998 then 6279042 else 0
                  else
                    if k == 1515358 then 6279096 else 0
                else
                  if k < 1523037 then
                    if k == 1521118 then 5982691 else 0
                  else
                    if k == 1523037 then 5224098 else 0
            else
              if k < 1530717 then
                if k < 1529278 then
                  if k < 1528798 then
                    if k == 1523155 then 5224152 else 0
                  else
                    if k == 1528798 then 5223342 else 0
                else
                  if k < 1530357 then
                    if k == 1529278 then 5223288 else 0
                  else
                    if k == 1530357 then 6279420 else 0
              else
                if k < 1531197 then
                  if k < 1530835 then
                    if k == 1530717 then 5983069 else 0
                  else
                    if k == 1530835 then 5223774 else 0
                else
                  if k < 1531315 then
                    if k == 1531197 then 5223666 else 0
                  else
                    if k == 1531315 then 5983177 else 0
        else
          if k < 1561903 then
            if k < 1553743 then
              if k < 1547623 then
                if k < 1536477 then
                  if k == 1531675 then 6279528 else 0
                else
                  if k < 1537435 then
                    if k == 1536477 then 6279852 else 0
                  else
                    if k == 1537435 then 6279906 else 0
              else
                if k < 1551703 then
                  if k < 1547863 then
                    if k == 1547623 then 5223671 else 0
                  else
                    if k == 1547863 then 5223779 else 0
                else
                  if k < 1553623 then
                    if k == 1551703 then 4038694 else 0
                  else
                    if k == 1553623 then 5075603 else 0
            else
              if k < 1561063 then
                if k < 1559383 then
                  if k == 1553743 then 5075495 else 0
                else
                  if k < 1559863 then
                    if k == 1559383 then 4186547 else 0
                  else
                    if k == 1559863 then 4186439 else 0
              else
                if k < 1561423 then
                  if k < 1561303 then
                    if k == 1561063 then 5223293 else 0
                  else
                    if k == 1561303 then 4037938 else 0
                else
                  if k < 1561783 then
                    if k == 1561423 then 5075117 else 0
                  else
                    if k == 1561783 then 4186061 else 0
          else
            if k < 1634234 then
              if k < 1565983 then
                if k < 1562143 then
                  if k == 1561903 then 4037884 else 0
                else
                  if k < 1565143 then
                    if k == 1562143 then 4037885 else 0
                  else
                    if k == 1565143 then 4038371 else 0
              else
                if k < 1621994 then
                  if k < 1621756 then
                    if k == 1565983 then 4038263 else 0
                  else
                    if k == 1621756 then 7075487 else 0
                else
                  if k < 1633276 then
                    if k == 1621994 then 7075541 else 0
                  else
                    if k == 1633276 then 5890079 else 0
            else
              if k < 1654746 then
                if k < 1638073 then
                  if k < 1637353 then
                    if k == 1634234 then 5890133 else 0
                  else
                    if k == 1637353 then 7076297 else 0
                else
                  if k < 1654268 then
                    if k == 1638073 then 5890889 else 0
                  else
                    if k == 1654268 then 7205141 else 0
              else
                if k < 1662906 then
                  if k < 1661948 then
                    if k == 1654746 then 7205195 else 0
                  else
                    if k == 1661948 then 6279041 else 0
                else
                  if k < 1670105 then
                    if k == 1662906 then 6279095 else 0
                  else
                    if k == 1670105 then 7205951 else 0
      else
        if k < 1699251 then
          if k < 1691454 then
            if k < 1686773 then
              if k < 1682934 then
                if k < 1679094 then
                  if k == 1670585 then 6279851 else 0
                else
                  if k < 1679214 then
                    if k == 1679094 then 7205144 else 0
                  else
                    if k == 1679214 then 6279044 else 0
              else
                if k < 1684974 then
                  if k < 1683294 then
                    if k == 1682934 then 7075490 else 0
                  else
                    if k == 1683294 then 5890082 else 0
                else
                  if k < 1685214 then
                    if k == 1684974 then 5982693 else 0
                  else
                    if k == 1685214 then 5853039 else 0
            else
              if k < 1687133 then
                if k < 1686893 then
                  if k == 1686773 then 5131059 else 0
                else
                  if k < 1687011 then
                    if k == 1686893 then 5223668 else 0
                  else
                    if k == 1687011 then 4834814 else 0
              else
                if k < 1687371 then
                  if k < 1687251 then
                    if k == 1687133 then 4834706 else 0
                  else
                    if k == 1687251 then 5223776 else 0
                else
                  if k < 1690614 then
                    if k == 1687371 then 5131167 else 0
                  else
                    if k == 1690614 then 5130681 else 0
          else
            if k < 1695411 then
              if k < 1694453 then
                if k < 1692654 then
                  if k == 1691454 then 4074927 else 0
                else
                  if k < 1693374 then
                    if k == 1692654 then 5223290 else 0
                  else
                    if k == 1693374 then 4037882 else 0
              else
                if k < 1694691 then
                  if k < 1694573 then
                    if k == 1694453 then 7075868 else 0
                  else
                    if k == 1694573 then 5983071 else 0
                else
                  if k < 1695293 then
                    if k == 1694691 then 3908714 else 0
                  else
                    if k == 1695293 then 3908606 else 0
            else
              if k < 1698293 then
                if k < 1696734 then
                  if k < 1695531 then
                    if k == 1695411 then 5983179 else 0
                  else
                    if k == 1695531 then 7075976 else 0
                else
                  if k < 1697214 then
                    if k == 1696734 then 4834328 else 0
                  else
                    if k == 1697214 then 3908228 else 0
              else
                if k < 1698771 then
                  if k < 1698653 then
                    if k == 1698293 then 7205522 else 0
                  else
                    if k == 1698653 then 5853417 else 0
                else
                  if k < 1699133 then
                    if k == 1698771 then 4038368 else 0
                  else
                    if k == 1699133 then 4038260 else 0
        else
          if k < 1750718 then
            if k < 1701531 then
              if k < 1700573 then
                if k < 1699611 then
                  if k == 1699251 then 5853525 else 0
                else
                  if k < 1700333 then
                    if k == 1699611 then 7205630 else 0
                  else
                    if k == 1700333 then 6279422 else 0
              else
                if k < 1701053 then
                  if k < 1700811 then
                    if k == 1700573 then 5890460 else 0
                  else
                    if k == 1700811 then 4075413 else 0
                else
                  if k < 1701291 then
                    if k == 1701053 then 4075305 else 0
                  else
                    if k == 1701291 then 5890568 else 0
            else
              if k < 1735609 then
                if k < 1719292 then
                  if k == 1701531 then 6279530 else 0
                else
                  if k < 1720250 then
                    if k == 1719292 then 6908788 else 0
                  else
                    if k == 1720250 then 6908842 else 0
              else
                if k < 1748798 then
                  if k < 1747958 then
                    if k == 1735609 then 6909598 else 0
                  else
                    if k == 1747958 then 6927312 else 0
                else
                  if k < 1749998 then
                    if k == 1748798 then 6927366 else 0
                  else
                    if k == 1749998 then 6908790 else 0
          else
            if k < 1762238 then
              if k < 1752035 then
                if k < 1751797 then
                  if k == 1750718 then 6908844 else 0
                else
                  if k < 1751917 then
                    if k == 1751797 then 6927690 else 0
                  else
                    if k == 1751917 then 6909168 else 0
              else
                if k < 1752755 then
                  if k < 1752637 then
                    if k == 1752035 then 4816291 else 0
                  else
                    if k == 1752637 then 4816183 else 0
                else
                  if k < 1752875 then
                    if k == 1752755 then 6909276 else 0
                  else
                    if k == 1752875 then 6927798 else 0
            else
              if k < 1766315 then
                if k < 1764275 then
                  if k < 1764157 then
                    if k == 1762238 then 4815805 else 0
                  else
                    if k == 1764157 then 6909600 else 0
                else
                  if k < 1766077 then
                    if k == 1764275 then 6909654 else 0
                  else
                    if k == 1766077 then 6928122 else 0
              else
                if k < 1777470 then
                  if k < 1776630 then
                    if k == 1766315 then 6928176 else 0
                  else
                    if k == 1776630 then 7186620 else 0
                else
                  if k < 1782750 then
                    if k == 1777470 then 7186674 else 0
                  else
                    if k == 1782750 then 7038444 else 0
    else
      if k < 1941071 then
        if k < 1879774 then
          if k < 1813335 then
            if k < 1790910 then
              if k < 1784787 then
                if k < 1784309 then
                  if k == 1783230 then 7038498 else 0
                else
                  if k < 1784669 then
                    if k == 1784309 then 7186998 else 0
                  else
                    if k == 1784669 then 7038822 else 0
              else
                if k < 1785267 then
                  if k < 1785149 then
                    if k == 1784787 then 5075599 else 0
                  else
                    if k == 1785149 then 5075491 else 0
                else
                  if k < 1785627 then
                    if k == 1785267 then 7038930 else 0
                  else
                    if k == 1785627 then 7187106 else 0
            else
              if k < 1798589 then
                if k < 1792829 then
                  if k == 1790910 then 5075113 else 0
                else
                  if k < 1792947 then
                    if k == 1792829 then 7039254 else 0
                  else
                    if k == 1792947 then 7039308 else 0
              else
                if k < 1809255 then
                  if k < 1799067 then
                    if k == 1798589 then 7187430 else 0
                  else
                    if k == 1799067 then 7187484 else 0
                else
                  if k < 1809975 then
                    if k == 1809255 then 7038827 else 0
                  else
                    if k == 1809975 then 7038935 else 0
          else
            if k < 1816095 then
              if k < 1815255 then
                if k < 1813815 then
                  if k == 1813335 then 6909173 else 0
                else
                  if k < 1815015 then
                    if k == 1813815 then 6909281 else 0
                  else
                    if k == 1815015 then 7038449 else 0
              else
                if k < 1815735 then
                  if k < 1815375 then
                    if k == 1815255 then 6908795 else 0
                  else
                    if k == 1815375 then 5853040 else 0
                else
                  if k < 1815855 then
                    if k == 1815735 then 5853094 else 0
                  else
                    if k == 1815855 then 5982695 else 0
            else
              if k < 1827255 then
                if k < 1823415 then
                  if k < 1821495 then
                    if k == 1816095 then 5853041 else 0
                  else
                    if k == 1821495 then 5853850 else 0
                else
                  if k < 1823535 then
                    if k == 1823415 then 5983181 else 0
                  else
                    if k == 1823535 then 5983073 else 0
              else
                if k < 1875694 then
                  if k < 1827615 then
                    if k == 1827255 then 5853527 else 0
                  else
                    if k == 1827615 then 5853419 else 0
                else
                  if k < 1879534 then
                    if k == 1875694 then 6297565 else 0
                  else
                    if k == 1879534 then 6038310 else 0
        else
          if k < 1908446 then
            if k < 1894893 then
              if k < 1887214 then
                if k < 1883373 then
                  if k == 1879774 then 6038256 else 0
                else
                  if k < 1883851 then
                    if k == 1883373 then 5131488 else 0
                  else
                    if k == 1883851 then 5131542 else 0
              else
                if k < 1891053 then
                  if k < 1887934 then
                    if k == 1887214 then 5130732 else 0
                  else
                    if k == 1887934 then 5130678 else 0
                else
                  if k < 1892011 then
                    if k == 1891053 then 6039066 else 0
                  else
                    if k == 1892011 then 6039120 else 0
            else
              if k < 1895613 then
                if k < 1895133 then
                  if k == 1894893 then 6297943 else 0
                else
                  if k < 1895371 then
                    if k == 1895133 then 6038634 else 0
                  else
                    if k == 1895371 then 5131164 else 0
              else
                if k < 1896091 then
                  if k < 1895851 then
                    if k == 1895613 then 5131056 else 0
                  else
                    if k == 1895851 then 6038742 else 0
                else
                  if k < 1908206 then
                    if k == 1896091 then 6298051 else 0
                  else
                    if k == 1908206 then 6297564 else 0
          else
            if k < 1923805 then
              if k < 1916363 then
                if k < 1912286 then
                  if k == 1908446 then 6297618 else 0
                else
                  if k < 1916125 then
                    if k == 1912286 then 6038257 else 0
                  else
                    if k == 1916125 then 5261142 else 0
              else
                if k < 1920446 then
                  if k < 1919966 then
                    if k == 1916363 then 5261196 else 0
                  else
                    if k == 1919966 then 5260386 else 0
                else
                  if k < 1923565 then
                    if k == 1920446 then 5260332 else 0
                  else
                    if k == 1923565 then 6297942 else 0
            else
              if k < 1924763 then
                if k < 1924285 then
                  if k < 1924043 then
                    if k == 1923805 then 6038635 else 0
                  else
                    if k == 1924043 then 5260818 else 0
                else
                  if k < 1924523 then
                    if k == 1924285 then 5260710 else 0
                  else
                    if k == 1924523 then 6038743 else 0
              else
                if k < 1928603 then
                  if k < 1927645 then
                    if k == 1924763 then 6298050 else 0
                  else
                    if k == 1927645 then 6298374 else 0
                else
                  if k < 1940711 then
                    if k == 1928603 then 6298428 else 0
                  else
                    if k == 1940711 then 5260715 else 0
      else
        if k < 2005735 then
          if k < 1973230 then
            if k < 1952951 then
              if k < 1946831 then
                if k < 1944791 then
                  if k == 1941071 then 5260823 else 0
                else
                  if k < 1944911 then
                    if k == 1944791 then 5131061 else 0
                  else
                    if k == 1944911 then 5131169 else 0
              else
                if k < 1952471 then
                  if k < 1952231 then
                    if k == 1946831 then 4075738 else 0
                  else
                    if k == 1952231 then 5260337 else 0
                else
                  if k < 1952591 then
                    if k == 1952471 then 5130683 else 0
                  else
                    if k == 1952591 then 4074982 else 0
            else
              if k < 1954511 then
                if k < 1953071 then
                  if k == 1952951 then 4074928 else 0
                else
                  if k < 1953311 then
                    if k == 1953071 then 4204583 else 0
                  else
                    if k == 1953311 then 4074929 else 0
              else
                if k < 1958351 then
                  if k < 1954991 then
                    if k == 1954511 then 4205069 else 0
                  else
                    if k == 1954991 then 4204961 else 0
                else
                  if k < 1959071 then
                    if k == 1958351 then 4075415 else 0
                  else
                    if k == 1959071 then 4075307 else 0
          else
            if k < 1981629 then
              if k < 1977790 then
                if k < 1973950 then
                  if k == 1973230 then 7205142 else 0
                else
                  if k < 1977310 then
                    if k == 1973950 then 7205196 else 0
                  else
                    if k == 1977310 then 7075488 else 0
              else
                if k < 1981149 then
                  if k < 1980909 then
                    if k == 1977790 then 7075542 else 0
                  else
                    if k == 1980909 then 7205520 else 0
                else
                  if k < 1981387 then
                    if k == 1981149 then 7075866 else 0
                  else
                    if k == 1981387 then 5131165 else 0
            else
              if k < 1989309 then
                if k < 1982107 then
                  if k < 1981867 then
                    if k == 1981629 then 5131057 else 0
                  else
                    if k == 1981867 then 7075974 else 0
                else
                  if k < 1985470 then
                    if k == 1982107 then 7205628 else 0
                  else
                    if k == 1985470 then 5130679 else 0
              else
                if k < 1993149 then
                  if k < 1989547 then
                    if k == 1989309 then 7076298 else 0
                  else
                    if k == 1989547 then 7076352 else 0
                else
                  if k < 1993627 then
                    if k == 1993149 then 7205952 else 0
                  else
                    if k == 1993627 then 7206006 else 0
        else
          if k < 2038247 then
            if k < 2010655 then
              if k < 2009815 then
                if k < 2006575 then
                  if k == 2005735 then 7075871 else 0
                else
                  if k < 2009575 then
                    if k == 2006575 then 7075979 else 0
                  else
                    if k == 2009575 then 7075493 else 0
              else
                if k < 2010295 then
                  if k < 2009935 then
                    if k == 2009815 then 5890084 else 0
                  else
                    if k == 2009935 then 6927317 else 0
                else
                  if k < 2010415 then
                    if k == 2010295 then 6038261 else 0
                  else
                    if k == 2010415 then 5890138 else 0
            else
              if k < 2018095 then
                if k < 2012335 then
                  if k < 2011855 then
                    if k == 2010655 then 5890085 else 0
                  else
                    if k == 2011855 then 6927695 else 0
                else
                  if k < 2017975 then
                    if k == 2012335 then 6927803 else 0
                  else
                    if k == 2017975 then 6038639 else 0
              else
                if k < 2023855 then
                  if k < 2020015 then
                    if k == 2018095 then 6038747 else 0
                  else
                    if k == 2020015 then 5890894 else 0
                else
                  if k < 2024095 then
                    if k == 2023855 then 5890571 else 0
                  else
                    if k == 2024095 then 5890463 else 0
          else
            if k < 2043167 then
              if k < 2038967 then
                if k < 2038487 then
                  if k == 2038247 then 6279046 else 0
                else
                  if k < 2038607 then
                    if k == 2038487 then 7205147 else 0
                  else
                    if k == 2038607 then 7186625 else 0
              else
                if k < 2039327 then
                  if k < 2039087 then
                    if k == 2038967 then 6297569 else 0
                  else
                    if k == 2039087 then 6279047 else 0
                else
                  if k < 2042327 then
                    if k == 2039327 then 6279100 else 0
                  else
                    if k == 2042327 then 7205525 else 0
            else
              if k < 2050847 then
                if k < 2045087 then
                  if k < 2044367 then
                    if k == 2043167 then 7205633 else 0
                  else
                    if k == 2044367 then 7187003 else 0
                else
                  if k < 2050487 then
                    if k == 2045087 then 7187111 else 0
                  else
                    if k == 2050487 then 6297947 else 0
              else
                if k < 2052767 then
                  if k < 2052527 then
                    if k == 2050847 then 6298055 else 0
                  else
                    if k == 2052527 then 6279425 else 0
                else
                  if k < 2056607 then
                    if k == 2052767 then 6279533 else 0
                  else
                    if k == 2056607 then 6279856 else 0
def matrix0 (k : Nat) : List Nat := tables0[k%9]!
def map0 (k : Nat) (i : Fin 7) : Fin 16 :=
  ⟨(k/9/7^i.val)%7,by have := Nat.mod_lt (k/9/7^i.val) (by decide : 0<7); omega⟩
def ri (i : Fin 3) : Fin 7 := ⟨i.val,by omega⟩
def ci (j : Fin 4) : Fin 7 := ⟨3+j.val,by omega⟩
def residualAdj0 (r : Fin 8) (x y z : Fin 16) (c : Fin 64) (i j : Fin 7) : Bool :=
  if hi : i.val<3 then
    if hj : j.val<3 then rrBit r ⟨i.val,hi⟩ ⟨j.val,hj⟩
    else rcBit x y z ⟨i.val,hi⟩ ⟨j.val-3,by omega⟩
  else
    if hj : j.val<3 then rcBit x y z ⟨j.val,hj⟩ ⟨i.val-3,by omega⟩
    else ccBit c ⟨i.val-3,by omega⟩ ⟨j.val-3,by omega⟩
def witnessOK0 (r : Fin 8) (x y z : Fin 16) (c : Fin 64) : Bool :=
  let k := witness0 (key0 r x y z c)
  let m := matrix0 k
  let p := map0 k
  decide ((List.finRange 7).map p).Nodup &&
  (List.finRange 7).all (fun i =>
    ((i.val<3 && (p i).val<3) || (i.val>=3 && (p i).val>=3 && (p i).val<7)) &&
    (List.finRange 7).all (fun j => !residualAdj0 r x y z c i j || digit m (p i) (p j)!=0))
def check0 (r : Fin 8) : Bool :=
  (rowChoices r 0).all (fun x => (rowChoices r 1).all (fun y =>
    (rowChoices r 2).all (fun z => (List.finRange 64).all (fun c =>
      !cleanValid x y z c || witnessOK0 r x y z c))))
/-- Generic transfer from a successful exhaustive checker to a single row-code. -/
theorem check0_covers (r : Fin 8) (x y z : Fin 16) (c : Fin 64)
    (h : check0 r=true)
    (hx : x∈rowChoices r 0) (hy : y∈rowChoices r 1) (hz : z∈rowChoices r 2)
    (hc : cleanValid x y z c=true) : witnessOK0 r x y z c=true := by
  unfold check0 at h
  have h1 := List.all_eq_true.mp h x hx
  have h2 := List.all_eq_true.mp h1 y hy
  have h3 := List.all_eq_true.mp h2 z hz
  have h4 := List.all_eq_true.mp h3 c (by simp)
  simpa [hc] using h4

end Main7A2.Collab.OneTwoCertificates
#print axioms Main7A2.Collab.OneTwoCertificates.check0_covers
