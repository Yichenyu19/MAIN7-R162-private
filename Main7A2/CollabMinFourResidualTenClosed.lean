import Main7A2.CollabMinFourResidualTenLabels
import Main7A2.CollabMinFourResidualTenEncoding
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Collab
open SixDensityLocal OneTwoCertificates
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem residual_decide_congr {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) : decide P=decide Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp_all

theorem residual_cross_count (b c : Fin 32) (j : Fin 5) :
    countTrue (fun i : Fin 5 => cross10 b c i j)=
      (if j.val<2 then 1 else 2)+(if row5 b j then 1 else 0)+(if row5 c j then 1 else 0) := by
  rw [countTrue5]
  by_cases hj : j.val<2
  · have hn : ¬2≤j.val := by omega
    simp [cross10,hj,hn]
  · have hp : 2≤j.val := by omega
    simp [cross10,hj,hp]

theorem residual_ten_impossible (hc : SixCritical G) (hmin : ∀ v, 4≤G.degree v)
    (h4 : (degreeClass G 4).card=3) (h5 : (degreeClass G 5).card=2)
    (h6 : (degreeClass G 6).card=5) : False := by
  classical
  let L := degreeClass G 4 ∪ degreeClass G 5
  let Q := degreeClass G 6
  obtain ⟨el,eq,hl,hB,hshared,hprivate,hno0,hno1,hcore⟩ :=
    residual_ten_labels hc hmin h4 h5 h6
  let al (i j : Fin 5) : Bool := decide (G.Adj (el i) (el j))
  let aq (i j : Fin 5) : Bool := decide (G.Adj (eq i) (eq j))
  let b := residualRowCode5 (fun j => decide (G.Adj (el 3) (eq j)))
  let c := residualRowCode5 (fun j => decide (G.Adj (el 4) (eq j)))
  let l := residualEncode5 al
  let q := residualEncode5 aq
  have elBit (i j : Fin 5) : edge5 l i j=al i j := by
    apply residualEncode5_exact
    · intro x y
      exact residual_decide_congr ⟨fun h => h.symm,fun h => h.symm⟩
    · intro x
      simp [al]
  have eqBit (i j : Fin 5) : edge5 q i j=aq i j := by
    apply residualEncode5_exact
    · intro x y
      exact residual_decide_congr ⟨fun h => h.symm,fun h => h.symm⟩
    · intro x
      simp [aq]
  have bBit (j : Fin 5) : row5 b j=decide (G.Adj (el 3) (eq j)) :=
    residualRowCode5_exact _ j
  have cBit (j : Fin 5) : row5 c j=decide (G.Adj (el 4) (eq j)) :=
    residualRowCode5_exact _ j
  have crossBit (i j : Fin 5) : cross10 b c i j=decide (G.Adj (el i) (eq j)) := by
    fin_cases i
    · change decide (2≤j.val)=decide (G.Adj (el 0) (eq j))
      exact residual_decide_congr (hshared 0 j (by decide)).symm
    · change decide (2≤j.val)=decide (G.Adj (el 1) (eq j))
      exact residual_decide_congr (hshared 1 j (by decide)).symm
    · change decide (j.val<2)=decide (G.Adj (el 2) (eq j))
      exact residual_decide_congr (hprivate j).symm
    · exact bBit j
    · exact cBit j
  have hlvalid : lowValid10 l=true := by
    have hall : (List.finRange 5).all (fun i => countTrue (edge5 l i)==(if i.val<2 then 1 else 2))=true := by
      apply List.all_eq_true.mpr
      intro i _
      rw [show edge5 l i=al i from funext (elBit i)]
      have he := countTrue_adj_right (G:=G) L el (el i : V)
      change (countTrue (al i):ℤ)=neighboursIn G L (el i) at he
      have h := hl i
      change neighboursIn G L (el i)=(if i.val<2 then 1 else 2) at h
      by_cases hi : i.val<2 <;> simp [hi] at h ⊢ <;> omega
    have h0 : edge5 l 2 0=false := by rw [elBit]; simp [al,hno0]
    have h1 : edge5 l 2 1=false := by rw [elBit]; simp [al,hno1]
    unfold lowValid10
    rw [hall,h0,h1]
    rfl
  have hqvalid : coreValid10 q=true := by
    apply List.all_eq_true.mpr
    intro i _
    rw [show edge5 q i=aq i from funext (eqBit i)]
    have he := countTrue_adj_right (G:=G) Q eq (eq i : V)
    change (countTrue (aq i):ℤ)=neighboursIn G Q (eq i) at he
    have h := hcore i
    change 3≤neighboursIn G Q (eq i) at h
    exact decide_eq_true (by omega)
  have hbvalid : rowValid10 b=true := by
    unfold rowValid10
    rw [show row5 b=(fun j => decide (G.Adj (el 3) (eq j))) from funext bBit]
    have he := countTrue_adj_right (G:=G) Q eq (el 3 : V)
    have h := hB 3 (by decide)
    simp only [beq_iff_eq]
    change neighboursIn G Q (el 3)=3 at h
    omega
  have hcvalid : rowValid10 c=true := by
    unfold rowValid10
    rw [show row5 c=(fun j => decide (G.Adj (el 4) (eq j))) from funext cBit]
    have he := countTrue_adj_right (G:=G) Q eq (el 4 : V)
    have h := hB 4 (by decide)
    simp only [beq_iff_eq]
    change neighboursIn G Q (el 4)=3 at h
    omega
  have hAB := residual_class_disjoint (G:=G) 4 5 (by decide)
  have hLQ : Disjoint L Q := disjoint_union_left.mpr
    ⟨residual_class_disjoint 4 6 (by decide),residual_class_disjoint 5 6 (by decide)⟩
  have hcover : L∪Q=univ := residual_class_cover hc hmin
  have hv : tenValid b c q=true := by
    apply List.all_eq_true.mpr
    intro i _
    have hr := residual_row_exact hc hmin (eq i : V)
    rw [←neighboursIn_disjoint_union G hAB] at hr
    have hd := (mem_degreeClass G _ 6).1 (eq i).property
    change neighboursIn G L (eq i)+neighboursIn G Q (eq i)=(G.degree (eq i):ℤ) at hr
    rw [hd] at hr
    have hQ := countTrue_adj_right (G:=G) Q eq (eq i : V)
    change (countTrue (aq i):ℤ)=neighboursIn G Q (eq i) at hQ
    rw [←show edge5 q i=aq i from funext (eqBit i)] at hQ
    have hL := countTrue_adj_left (G:=G) L el (eq i : V)
    rw [←show (fun j : Fin 5 => cross10 b c j i)=(fun j => decide (G.Adj (el j) (eq i))) from
      funext (fun j => crossBit j i),residual_cross_count] at hL
    simp only [beq_iff_eq]
    by_cases hi : i.val<2 <;> cases hb : row5 b i <;> cases hc' : row5 c i <;>
      simp [hi,hb,hc'] at hL ⊢ <;> omega
  obtain ⟨m,hm,p,hp⟩ := ten_code_embedding l b c q hlvalid hbvalid hcvalid hqvalid hv
  let E : Fin 10 ≃ (univ : Finset V) := residualJoin el eq hLQ hcover
  let lab : V ↪ Fin 10 := ⟨fun v => E.symm ⟨v,mem_univ _⟩,
    fun v w h => congrArg Subtype.val (E.symm.injective h)⟩
  have labL (i : Fin 5) : lab (el i)=lowLabel10 i := by
    change E.symm ⟨(el i:V),mem_univ _⟩=lowLabel10 i
    have he : E (lowLabel10 i)=⟨(el i:V),mem_univ _⟩ :=
      Subtype.ext (residualJoin_left el eq hLQ hcover i)
    rw [←he,E.symm_apply_apply]
  have labQ (i : Fin 5) : lab (eq i)=fullLabel10 i := by
    change E.symm ⟨(eq i:V),mem_univ _⟩=fullLabel10 i
    have he : E (fullLabel10 i)=⟨(eq i:V),mem_univ _⟩ :=
      Subtype.ext (residualJoin_right el eq hLQ hcover i)
    rw [←he,E.symm_apply_apply]
  have hindex (v : V) : (∃ i : Fin 5, (el i:V)=v) ∨ (∃ i : Fin 5, (eq i:V)=v) := by
    have h : v∈L∪Q := by rw [hcover]; exact mem_univ _
    rcases mem_union.mp h with h|h
    · left
      exact ⟨el.symm ⟨v,h⟩,by simp⟩
    · right
      exact ⟨eq.symm ⟨v,h⟩,by simp⟩
  apply hc.no_six_colour
  apply residual_case_transfer m hm (lab.trans p)
  intro v w hadj
  apply hp
  rcases hindex v with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases hindex w with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [labL,labL,tenAdj_LL,elBit]
    simpa [al] using hadj
  · rw [labL,labQ,tenAdj_LQ,crossBit]
    exact decide_eq_true hadj
  · rw [labQ,labL,tenAdj_QL,crossBit]
    exact decide_eq_true hadj.symm
  · rw [labQ,labQ,tenAdj_QQ,eqBit]
    simpa [aq] using hadj

end Main7A2.Collab
#print axioms Main7A2.Collab.residual_ten_impossible
