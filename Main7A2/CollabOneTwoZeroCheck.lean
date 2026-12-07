import Main7A2.CollabOneTwoZeroCode
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Main7A2.Collab.OneTwoCertificates
theorem check0_0 : check0 0=true := by decide
theorem check0_1 : check0 1=true := by decide
theorem check0_2 : check0 2=true := by decide
theorem check0_3 : check0 3=true := by decide
theorem check0_4 : check0 4=true := by decide
theorem check0_5 : check0 5=true := by decide
theorem check0_6 : check0 6=true := by decide
theorem check0_7 : check0 7=true := by decide
theorem check0_all (r : Fin 8) : check0 r=true := by
  fin_cases r
  · exact check0_0
  · exact check0_1
  · exact check0_2
  · exact check0_3
  · exact check0_4
  · exact check0_5
  · exact check0_6
  · exact check0_7
theorem zero_code_covered (r : Fin 8) (x y z : Fin 16) (c : Fin 64)
    (hx : x∈rowChoices r 0) (hy : y∈rowChoices r 1) (hz : z∈rowChoices r 2)
    (hc : cleanValid x y z c=true) : witnessOK0 r x y z c=true :=
  check0_covers r x y z c (check0_all r) hx hy hz hc
end Main7A2.Collab.OneTwoCertificates
#print axioms Main7A2.Collab.OneTwoCertificates.zero_code_covered
