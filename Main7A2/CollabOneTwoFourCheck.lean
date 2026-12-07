import Main7A2.CollabOneTwoFourCode
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Main7A2.Collab.OneTwoCertificates
theorem check4_0 : check4 0=true := by decide
theorem check4_1 : check4 1=true := by decide
theorem check4_2 : check4 2=true := by decide
theorem check4_all (t : Fin 3) : check4 t=true := by
  fin_cases t
  · exact check4_0
  · exact check4_1
  · exact check4_2
theorem four_code_covered (t : Fin 3) (r : RRows4) (w : WRows4)
    (hr : r∈rowsR4 t) (hw : w∈rowsW4 t) (hc : cleanValid4 t r w=true) :
    witnessOK4 t r w=true := by
  have h := check4_all t
  unfold check4 at h
  have h1 := List.all_eq_true.mp h r hr
  have h2 := List.all_eq_true.mp h1 w hw
  simpa [hc] using h2
end Main7A2.Collab.OneTwoCertificates
#print axioms Main7A2.Collab.OneTwoCertificates.four_code_covered
