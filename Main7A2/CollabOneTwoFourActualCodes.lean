import Main7A2.CollabOneTwoFourPhysicalRows
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal OneTwoCertificates
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem residual_sum4 (v : V) :
    neighboursIn G (OneTwoResidual G) v =
      neighboursIn G (activeSix G) v + neighboursIn G (CleanSix G) v +
      neighboursIn G (degreeClass G 5) v := by
  have hRC : Disjoint (activeSix G) (CleanSix G) :=
    disjoint_left.mpr (fun _ hr hc' => (mem_sdiff.mp hr).2 (mem_union_right _ hc'))
  unfold OneTwoResidual
  rw [neighboursIn_disjoint_union G core_five_disjoint,neighboursIn_disjoint_union G hRC]

theorem no_cross_row4 (S : Finset V) (v : V) (h : ∀ w∈S, ¬G.Adj v w) :
    neighboursIn G S v=0 := by
  rw [r35c_neighboursIn_card]
  have he : S.filter (G.Adj v)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact h w (mem_filter.mp hw).1 (mem_filter.mp hw).2
  simp [he]

theorem one_two_four_actual_codes (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    (t : Fin 3) (er : Fin 3 ≃ activeSix G) (ec : Fin 4 ≃ CleanSix G)
    (ew : Fin 4 ≃ degreeClass G 5)
    (hr : ∀ i j, decide (G.Adj (er i : V) (er j : V))=canonR4 t i j)
    (hC : ∀ i j, decide (G.Adj (ec i : V) (ec j : V))=canonC4 t i j)
    (hw : ∀ i j, decide (G.Adj (ew i : V) (ew j : V))=canonW4 t i j)
    (hsr : sortedR4Fun t (fun i => cleanMask4 ec (er i : V)))
    (hsw : sortedW4Fun t (fun i => cleanMask4 ec (ew i : V))) :
    let r := makeR4 (fun i => cleanMask4 ec (er i : V))
    let w := makeW4 (fun i => cleanMask4 ec (ew i : V))
    r∈rowsR4 t ∧ w∈rowsW4 t ∧ cleanValid4 t r w=true := by
  dsimp only
  let fr : Fin 3 → Fin 16 := fun i => cleanMask4 ec (er i : V)
  let fw : Fin 4 → Fin 16 := fun i => cleanMask4 ec (ew i : V)
  have hcross (i : Fin 3) (j : Fin 4) : ¬G.Adj (er i : V) (ew j : V) := by
    intro e
    exact one_two_five_avoids_active hc h2 hQ hbad
      ((mem_degreeClass G (ew j : V) 5).1 (ew j).property) (er i).property e.symm
  have hrrow (i : Fin 3) : maskDegree4 (fr i)+countTrue (canonR4 t i)=4 := by
    have h := one_two_active_residual_degree hc h2 hQ hbad (er i).property
    rw [residual_sum4] at h
    have hz := no_cross_row4 (G:=G) (degreeClass G 5) (er i : V) (fun v hv => by
      intro e
      exact one_two_five_avoids_active hc h2 hQ hbad ((mem_degreeClass G v 5).1 hv)
        (er i).property e.symm)
    have hm := cleanMask4_degree ec (er i : V)
    have hn := countTrue_adj_right (G:=G) (activeSix G) er (er i : V)
    have he : (fun j => decide (G.Adj (er i : V) (er j : V)))=canonR4 t i := funext (hr i)
    rw [he] at hn
    change (maskDegree4 (fr i):ℤ)=_ at hm
    omega
  have hwrow (i : Fin 4) : maskDegree4 (fw i)+countTrue (canonW4 t i)=5 := by
    have h := one_two_five_residual_degree hc h2 hQ hbad (ew i).property
    rw [residual_sum4] at h
    have hz := no_cross_row4 (G:=G) (activeSix G) (ew i : V) (fun v hv =>
      one_two_five_avoids_active hc h2 hQ hbad ((mem_degreeClass G (ew i : V) 5).1 (ew i).property) hv)
    have hm := cleanMask4_degree ec (ew i : V)
    have hn := countTrue_adj_right (G:=G) (degreeClass G 5) ew (ew i : V)
    have he : (fun j => decide (G.Adj (ew i : V) (ew j : V)))=canonW4 t i := funext (hw i)
    rw [he] at hn
    change (maskDegree4 (fw i):ℤ)=_ at hm
    omega
  refine ⟨makeR4_mem t fr hsr hrrow,makeW4_mem t fw hsw hwrow,?_⟩
  unfold cleanValid4
  apply List.all_eq_true.mpr
  intro j _
  simp only [beq_iff_eq]
  have h := one_two_clean_residual_degree hc h2 hQ hbad (ec j).property
  rw [residual_sum4] at h
  have hR := countTrue_adj_left (G:=G) (activeSix G) er (ec j : V)
  have hW := countTrue_adj_left (G:=G) (degreeClass G 5) ew (ec j : V)
  have hC' := countTrue_adj_right (G:=G) (CleanSix G) ec (ec j : V)
  rw [show (fun i => decide (G.Adj (ec j : V) (ec i : V)))=canonC4 t j from funext (hC j)] at hC'
  have heR : (fun i : Fin 3 => (maskR4 (makeR4 fr) i).val.testBit j.val)=
      (fun i => decide (G.Adj (er i : V) (ec j : V))) := by
    funext i
    rw [mask_makeR4]
    exact cleanMask4_bit ec (er i : V) j
  have heW : (fun i : Fin 4 => (maskW4 (makeW4 fw) i).val.testBit j.val)=
      (fun i => decide (G.Adj (ew i : V) (ec j : V))) := by
    funext i
    rw [mask_makeW4]
    exact cleanMask4_bit ec (ew i : V) j
  change countTrue (fun i : Fin 3 => (maskR4 (makeR4 fr) i).val.testBit j.val)+
      countTrue (fun i : Fin 4 => (maskW4 (makeW4 fw) i).val.testBit j.val)=_ 
  rw [heR,heW]
  have hd : countTrue (canonC4 t j)+(if t.val=2 && j.val<2 then 3 else 4)=4 := by
    fin_cases t <;> fin_cases j <;> decide
  omega
end Main7A2.Collab
#print axioms Main7A2.Collab.one_two_four_actual_codes
