import Main7A2.CollabOneTwoFourActualCodes
import Main7A2.CollabOneTwoFourAdjBridge
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal OneTwoCertificates
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem one_two_four_residual_labels (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    (h5 : (degreeClass G 5).card=4) :
    ∃ m∈tables4, ∃ p : (OneTwoResidual G) ↪ Fin 16,
      (∀ v : OneTwoResidual G, (v:V)∈activeSix G → (p v).val<3) ∧
      (∀ v : OneTwoResidual G, (v:V)∈CleanSix G → (p v).val ≥ 3 ∧ (p v).val<7) ∧
      (∀ v : OneTwoResidual G, (v:V)∈degreeClass G 5 → (p v).val ≥ 7 ∧ (p v).val<11) ∧
      (∀ v w : OneTwoResidual G, G.Adj v w → digit m (p v) (p w)≠0) := by
  classical
  let R := activeSix G
  let C := CleanSix G
  let W := degreeClass G 5
  let B := OneTwoResidual G
  obtain ⟨t,er,ec,ew,hr,hC,hw,hsr,hsw⟩ := one_two_four_sorted_physical hc h2 hQ hbad h5
  let r := makeR4 (fun i => cleanMask4 ec (er i : V))
  let w := makeW4 (fun i => cleanMask4 ec (ew i : V))
  obtain ⟨hrowsR,hrowsW,hvalid⟩ := one_two_four_actual_codes hc h2 hQ hbad t er ec ew hr hC hw hsr hsw
  obtain ⟨m,hm,p,hpR,hpC,hpW,hpE⟩ := four_sorted_embedding t r w hrowsR hrowsW hvalid
  have hdRC : Disjoint R C := disjoint_left.mpr (fun _ hr hc' =>
    (mem_sdiff.mp hr).2 (mem_union_right _ hc'))
  have hdRW : Disjoint (R∪C) W := core_five_disjoint
  have hcover (v : B) : (v:V)∈R ∨ (v:V)∈C ∨ (v:V)∈W := by
    rcases mem_union.mp v.property with h|h
    · rcases mem_union.mp h with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  let lab (v : B) : Fin 11 :=
    if h : (v:V)∈R then rLabel4 (er.symm ⟨v,h⟩)
    else if h' : (v:V)∈C then cLabel4 (ec.symm ⟨v,h'⟩)
    else wLabel4 (ew.symm ⟨v,((hcover v).resolve_left h).resolve_left h'⟩)
  have labR {v : B} (h : (v:V)∈R) : lab v=rLabel4 (er.symm ⟨v,h⟩) := by simp [lab,h]
  have labC {v : B} (h : (v:V)∈C) : lab v=cLabel4 (ec.symm ⟨v,h⟩) := by
    have hn : (v:V)∉R := fun hh => disjoint_left.mp hdRC hh h
    simp [lab,hn,h]
  have labW {v : B} (h : (v:V)∈W) : lab v=wLabel4 (ew.symm ⟨v,h⟩) := by
    have hn : (v:V)∉R := fun hh => disjoint_left.mp hdRW (mem_union_left _ hh) h
    have hn' : (v:V)∉C := fun hh => disjoint_left.mp hdRW (mem_union_right _ hh) h
    simp [lab,hn,hn']
  have rangeR {v : B} (h : (v:V)∈R) : (lab v).val<3 := by
    rw [labR h]
    exact (er.symm ⟨v,h⟩).isLt
  have rangeC {v : B} (h : (v:V)∈C) : 3≤(lab v).val ∧ (lab v).val<7 := by
    rw [labC h]
    change 3≤3+(ec.symm ⟨v,h⟩).val ∧ 3+(ec.symm ⟨v,h⟩).val<7
    have := (ec.symm ⟨v,h⟩).isLt
    omega
  have rangeW {v : B} (h : (v:V)∈W) : 7≤(lab v).val ∧ (lab v).val<11 := by
    rw [labW h]
    change 7≤7+(ew.symm ⟨v,h⟩).val ∧ 7+(ew.symm ⟨v,h⟩).val<11
    have := (ew.symm ⟨v,h⟩).isLt
    omega
  have hinj : Function.Injective lab := by
    intro u v h
    have he := congrArg Fin.val h
    rcases hcover u with hu|hu|hu <;> rcases hcover v with hv|hv|hv
    · rw [labR hu,labR hv] at he
      change (er.symm ⟨u,hu⟩).val=(er.symm ⟨v,hv⟩).val at he
      apply Subtype.ext
      exact congrArg (fun x : R => (x:V)) (er.symm.injective (Fin.ext he))
    · have := rangeR hu; have := rangeC hv; omega
    · have := rangeR hu; have := rangeW hv; omega
    · have := rangeC hu; have := rangeR hv; omega
    · rw [labC hu,labC hv] at he
      change 3+(ec.symm ⟨u,hu⟩).val=3+(ec.symm ⟨v,hv⟩).val at he
      apply Subtype.ext
      have hh : ec.symm ⟨u,hu⟩=ec.symm ⟨v,hv⟩ := Fin.ext (by omega)
      exact congrArg (fun x : C => (x:V)) (ec.symm.injective hh)
    · have := rangeC hu; have := rangeW hv; omega
    · have := rangeW hu; have := rangeR hv; omega
    · have := rangeW hu; have := rangeC hv; omega
    · rw [labW hu,labW hv] at he
      change 7+(ew.symm ⟨u,hu⟩).val=7+(ew.symm ⟨v,hv⟩).val at he
      apply Subtype.ext
      have hh : ew.symm ⟨u,hu⟩=ew.symm ⟨v,hv⟩ := Fin.ext (by omega)
      exact congrArg (fun x : W => (x:V)) (ew.symm.injective hh)
  have crossRC {u v : B} (hu : (u:V)∈R) (hv : (v:V)∈C) (e : G.Adj u v) :
      residualAdj4 t r w (lab u) (lab v)=true := by
    rw [labR hu,labC hv,residualAdj4_RC]
    dsimp only [r]
    rw [mask_makeR4,cleanMask4_bit]
    simp [e]
  have crossWC {u v : B} (hu : (u:V)∈W) (hv : (v:V)∈C) (e : G.Adj u v) :
      residualAdj4 t r w (lab u) (lab v)=true := by
    rw [labW hu,labC hv,residualAdj4_WC]
    dsimp only [w]
    rw [mask_makeW4,cleanMask4_bit]
    simp [e]
  have hE (u v : B) (e : G.Adj u v) : residualAdj4 t r w (lab u) (lab v)=true := by
    rcases hcover u with hu|hu|hu <;> rcases hcover v with hv|hv|hv
    · rw [labR hu,labR hv,residualAdj4_RR,← hr]
      simp [e]
    · exact crossRC hu hv e
    · exact (one_two_five_avoids_active hc h2 hQ hbad ((mem_degreeClass G (v:V) 5).1 hv) hu e.symm).elim
    · rw [residualAdj4_symm]
      exact crossRC hv hu e.symm
    · rw [labC hu,labC hv,residualAdj4_CC,← hC]
      simp [e]
    · rw [residualAdj4_symm]
      exact crossWC hv hu e.symm
    · exact (one_two_five_avoids_active hc h2 hQ hbad ((mem_degreeClass G (u:V) 5).1 hu) hv e).elim
    · exact crossWC hu hv e
    · rw [labW hu,labW hv,residualAdj4_WW,← hw]
      simp [e]
  refine ⟨m,hm,(⟨lab,hinj⟩ : B ↪ Fin 11).trans p,?_,?_,?_,?_⟩
  · intro v hv
    exact hpR _ (rangeR hv)
  · intro v hv
    exact hpC _ (rangeC hv).1 (rangeC hv).2
  · intro v hv
    exact hpW _ (rangeW hv).1
  · intro u v e
    exact hpE _ _ (hE u v e)
end Main7A2.Collab
#print axioms Main7A2.Collab.one_two_four_residual_labels
