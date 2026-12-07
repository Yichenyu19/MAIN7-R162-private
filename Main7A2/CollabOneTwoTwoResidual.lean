import Main7A2.CollabOneTwoTwoPhysical
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal OneTwoCertificates

def fixedW2 (i j : Fin 16) : Bool :=
  (i.val>=7 && i.val<9 && j.val>=7 && j.val<9 && i != j) ||
  (i.val>=7 && i.val<9 && j.val>=3 && j.val<7)

theorem fixedW2_check : tables2.all (fun m => (List.finRange 16).all
    (fun i => (List.finRange 16).all (fun j => !fixedW2 i j || digit m i j != 0)))=true := by decide

theorem fixedW2_edge (m : List Nat) (hm : m∈tables2) (i j : Fin 16)
    (h : fixedW2 i j=true) : digit m i j≠0 := by
  have h1 := List.all_eq_true.mp fixedW2_check m hm
  have h2 := List.all_eq_true.mp h1 i (by simp)
  have h3 := List.all_eq_true.mp h2 j (by simp)
  simpa [h] using h3

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem one_two_two_residual_labels (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    (h5 : (degreeClass G 5).card=2) :
    ∃ m∈tables2, ∃ p : (OneTwoResidual G) ↪ Fin 16,
      (∀ v : OneTwoResidual G, (v:V)∈activeSix G → (p v).val<3) ∧
      (∀ v : OneTwoResidual G, (v:V)∈CleanSix G → (p v).val ≥ 3 ∧ (p v).val<7) ∧
      (∀ v : OneTwoResidual G, (v:V)∈degreeClass G 5 → (p v).val ≥ 7 ∧ (p v).val<9) ∧
      (∀ v w : OneTwoResidual G, G.Adj v w → digit m (p v) (p w)≠0) := by
  classical
  let B := OneTwoResidual G
  let K := activeSix G ∪ CleanSix G
  let W := degreeClass G 5
  obtain ⟨m,hm,p,hR,hC,hE⟩ := one_two_two_core_labels hc h2 hQ hbad h5
  let wi : W ≃ Fin 2 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact h5)
  have hcover (v : B) : (v:V)∈K ∨ (v:V)∈W := mem_union.mp v.property
  let lab (v : B) : Fin 16 :=
    if hw : (v:V)∈W then ⟨7+(wi ⟨v,hw⟩).val,by have := (wi ⟨v,hw⟩).isLt; omega⟩
    else p ⟨v,(hcover v).resolve_right hw⟩
  have labW {v : B} (hv : (v:V)∈W) : (lab v).val=7+(wi ⟨v,hv⟩).val := by simp [lab,hv]
  have labK {v : B} (hv : (v:V)∈K) : lab v=p ⟨v,hv⟩ := by
    have hn : (v:V)∉W := fun h => disjoint_left.mp core_five_disjoint hv h
    simp [lab,hn]
  have rangeW {v : B} (hv : (v:V)∈W) : (lab v).val ≥ 7 ∧ (lab v).val<9 := by
    rw [labW hv]
    have := (wi ⟨v,hv⟩).isLt
    omega
  have rangeK {v : B} (hv : (v:V)∈K) : (lab v).val<7 := by
    rw [labK hv]
    rcases mem_union.mp hv with h|h
    · have := hR ⟨v,hv⟩ h
      omega
    · exact (hC ⟨v,hv⟩ h).2
  have hinj : Function.Injective lab := by
    intro v w he
    have he' := congrArg Fin.val he
    rcases hcover v with hv|hv <;> rcases hcover w with hw|hw
    · rw [labK hv,labK hw] at he
      apply Subtype.ext
      exact congrArg (fun x : K => (x:V)) (p.injective he)
    · have := rangeK hv
      have := rangeW hw
      omega
    · have := rangeW hv
      have := rangeK hw
      omega
    · rw [labW hv,labW hw] at he'
      have hh : wi ⟨v,hv⟩=wi ⟨w,hw⟩ := Fin.ext (by omega)
      apply Subtype.ext
      exact congrArg (fun x : W => (x:V)) (wi.injective hh)
  have cross {v w : B} (hv : (v:V)∈W) (hw : (w:V)∈K) (e : G.Adj v w) :
      digit m (lab v) (lab w)≠0 := by
    have hcC : (w:V)∈CleanSix G := by
      rcases mem_union.mp hw with h|h
      · exact (one_two_five_avoids_active hc h2 hQ hbad ((mem_degreeClass G (v:V) 5).1 hv) h e).elim
      · exact h
    have h1 := rangeW hv
    have h2 := hC ⟨w,hw⟩ hcC
    apply fixedW2_edge m hm
    rw [labK hw]
    simp [fixedW2,h1.1,h1.2,h2.1,h2.2]
  refine ⟨m,hm,⟨lab,hinj⟩,?_,?_,?_,?_⟩
  · intro v hv
    change (lab v).val<3
    have hh : (v:V)∈K := mem_union_left _ hv
    rw [labK hh]
    exact hR _ hv
  · intro v hv
    change (lab v).val ≥ 3 ∧ (lab v).val<7
    have hh : (v:V)∈K := mem_union_right _ hv
    rw [labK hh]
    exact hC _ hv
  · exact fun v hv => rangeW hv
  · intro v w e
    change digit m (lab v) (lab w)≠0
    rcases hcover v with hv|hv <;> rcases hcover w with hw|hw
    · rw [labK hv,labK hw]
      exact hE ⟨v,hv⟩ ⟨w,hw⟩ e
    · rw [digit_symm]
      exact cross hw hv e.symm
    · exact cross hv hw e
    · have h1 := rangeW hv
      have h2 := rangeW hw
      have hn : lab v≠lab w := fun h => e.ne (congrArg Subtype.val (hinj h))
      apply fixedW2_edge m hm
      simp [fixedW2,h1.1,h1.2,h2.1,h2.2,hn]

end Main7A2.Collab
#print axioms Main7A2.Collab.one_two_two_residual_labels
