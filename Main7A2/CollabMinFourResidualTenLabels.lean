import Main7A2.CollabMinFourResidualTenStructure
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.Collab
open SixDensityLocal OneTwoCertificates
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The normalized five-by-five labelling forced by the actual graph.
The first two low labels are the shared quartics, label 2 is the
private quartic, and 3,4 are the quintics. The first two full labels
are the private supports. -/
theorem residual_ten_labels (hc : SixCritical G) (hmin : ∀ v, 4≤G.degree v)
    (h4 : (degreeClass G 4).card=3) (h5 : (degreeClass G 5).card=2)
    (h6 : (degreeClass G 6).card=5) :
    ∃ el : Fin 5 ≃ ↥(degreeClass G 4 ∪ degreeClass G 5),
    ∃ eq : Fin 5 ≃ ↥(degreeClass G 6),
      (∀ i : Fin 5, neighboursIn G (degreeClass G 4 ∪ degreeClass G 5) (el i)=
        (if i.val<2 then 1 else 2)) ∧
      (∀ i : Fin 5, i.val≥3 → neighboursIn G (degreeClass G 6) (el i)=3) ∧
      (∀ i j : Fin 5, i.val<2 → (G.Adj (el i) (eq j) ↔ 2≤j.val)) ∧
      (∀ j : Fin 5, G.Adj (el 2) (eq j) ↔ j.val<2) ∧
      ¬G.Adj (el 2) (el 0) ∧ ¬G.Adj (el 2) (el 1) ∧
      (∀ j : Fin 5, 3≤neighboursIn G (degreeClass G 6) (eq j)) := by
  classical
  let A := degreeClass G 4
  let B := degreeClass G 5
  let Q := degreeClass G 6
  let L := A∪B
  obtain ⟨a,ha4,haP,hother,hfive,hcore⟩ := residual_ten_structure hc hmin h4 h5 h6
  let P := FullRow G a
  let R := Q\P
  let U := A.erase a
  let T : Finset V := {a}
  have haA : a∈A := (mem_degreeClass G a 4).2 ha4
  have hAc : A.card=3 := h4
  have hBc : B.card=2 := h5
  have hQc : Q.card=5 := h6
  have hPc : P.card=2 := haP
  have hPsub : P⊆Q := residual_fullRow_subset a
  have hRc : R.card=3 := by
    change (Q\P).card=3
    rw [card_sdiff_of_subset hPsub,hQc,hPc]
  have hUc : U.card=2 := by
    change (A.erase a).card=2
    rw [card_erase_of_mem haA,hAc]
  have hTc : T.card=1 := card_singleton a
  have hUT : Disjoint U T := by
    apply disjoint_left.mpr
    intro v hv ht
    have hne := (mem_erase.mp hv).1
    exact hne (mem_singleton.mp ht)
  have hUTA : U∪T=A := by
    ext v
    by_cases hv : v=a
    · subst v; simp [U,T,haA]
    · simp [U,T,hv]
  have hPR : Disjoint P R := disjoint_sdiff
  have hPRQ : P∪R=Q := by
    ext v
    change v∈P∪(Q\P) ↔ v∈Q
    constructor
    · intro h
      rcases mem_union.mp h with h|h
      · exact hPsub h
      · exact (mem_sdiff.mp h).1
    · intro h
      by_cases hp : v∈P
      · exact mem_union_left _ hp
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h,hp⟩)
  have hAB : Disjoint A B := residual_class_disjoint 4 5 (by decide)
  let eu : Fin 2 ≃ U := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hUc)).symm
  let et : Fin 1 ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hTc)).symm
  let eb : Fin 2 ≃ B := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hBc)).symm
  let ep : Fin 2 ≃ P := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hPc)).symm
  let er : Fin 3 ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hRc)).symm
  let ea : Fin 3 ≃ A := residualJoin eu et hUT hUTA
  let el : Fin 5 ≃ L := residualJoin ea eb hAB rfl
  let eq : Fin 5 ≃ Q := residualJoin ep er hPR hPRQ
  have hlU (i : Fin 5) (hi : i.val<2) : G.degree (el i)=4 ∧ (el i:V)≠a := by
    let j : Fin 2 := ⟨i.val,hi⟩
    have h1 := residualJoin_left ea eb hAB (rfl : A∪B=L) (⟨i.val,by omega⟩:Fin 3)
    have h2 := residualJoin_left eu et hUT hUTA j
    have he : (el i:V)=(eu j:V) := h1.trans h2
    rw [he]
    exact ⟨(mem_degreeClass G _ 4).1 (mem_erase.mp (eu j).property).2,
      (mem_erase.mp (eu j).property).1⟩
  have hla : (el (2:Fin 5):V)=a := by
    have h1 := residualJoin_left ea eb hAB (rfl : A∪B=L) (2:Fin 3)
    have h2 := residualJoin_right eu et hUT hUTA (0:Fin 1)
    have he : (el (2:Fin 5):V)=(et 0:V) := h1.trans h2
    rw [he]
    exact mem_singleton.mp (et 0).property
  have hlB (i : Fin 5) (hi : i.val ≥ 3) : G.degree (el i)=5 := by
    let j : Fin 2 := ⟨i.val-3,by omega⟩
    have he : (⟨3+j.val,by have := j.isLt; omega⟩:Fin 5)=i := by
      apply Fin.ext
      change 3+(i.val-3)=i.val
      omega
    have h := residualJoin_right ea eb hAB (rfl : A∪B=L) j
    rw [he] at h
    change (el i:V)=(eb j:V) at h
    rw [h]
    exact (mem_degreeClass G _ 5).1 (eb j).property
  have hqP (j : Fin 5) : (eq j:V)∈P ↔ j.val<2 := by
    by_cases hj : j.val<2
    · have h : (eq j:V)=(ep ⟨j.val,hj⟩:V) := residualJoin_left ep er hPR hPRQ ⟨j.val,hj⟩
      rw [h]
      exact ⟨fun _ => hj,fun _ => (ep ⟨j.val,hj⟩).property⟩
    · let k : Fin 3 := ⟨j.val-2,by omega⟩
      have he : (⟨2+k.val,by have := k.isLt; omega⟩:Fin 5)=j := by
        apply Fin.ext
        change 2+(j.val-2)=j.val
        omega
      have h := residualJoin_right ep er hPR hPRQ k
      rw [he] at h
      change (eq j:V)=(er k:V) at h
      rw [h]
      exact ⟨fun hh => False.elim (disjoint_left.mp hPR hh (er k).property),fun hh => (hj hh).elim⟩
  have hfull (i : Fin 5) (hi : i.val<2) : FullRow G (el i)=R :=
    hother (el i) (hlU i hi).1 (hlU i hi).2
  have hLrow (v : V) : neighboursIn G L v+neighboursIn G Q v=(G.degree v:ℤ) := by
    change neighboursIn G (A∪B) v+neighboursIn G Q v=_
    rw [neighboursIn_disjoint_union G hAB]
    exact residual_row_exact hc hmin v
  have hpriv : neighboursIn G Q a=2 := by
    rw [residual_fullRow_card]
    exact_mod_cast haP
  have hq6 (j : Fin 5) : G.degree (eq j)=6 :=
    (mem_degreeClass G _ 6).1 (eq j).property
  have hmem (v : V) (j : Fin 5) : G.Adj v (eq j) ↔ (eq j:V)∈FullRow G v := by
    simp [FullRow,hq6 j]
  have hno (i : Fin 5) (hi : i.val<2) : ¬G.Adj (el 2) (el i) := by
    rw [hla]
    intro e
    have h := six_full_row_of_low hc e (by have := (hlU i hi).1; omega)
    change 7-(G.degree (el i):ℤ)≤neighboursIn G Q a at h
    have := (hlU i hi).1
    omega
  refine ⟨el,eq,?_,?_,?_,?_,hno 0 (by decide),hno 1 (by decide),?_⟩
  · intro i
    change neighboursIn G L (el i)=(if i.val<2 then 1 else 2)
    by_cases hi : i.val<2
    · have h := hLrow (el i)
      have hr := residual_fullRow_card (G:=G) (el i)
      rw [hfull i hi,hRc] at hr
      have hd := (hlU i hi).1
      change neighboursIn G Q (el i)=3 at hr
      simp only [hi,if_true]
      omega
    · by_cases hi2 : i.val=2
      · have he : i=(2:Fin 5) := Fin.ext hi2
        subst i
        rw [hla]
        have h := hLrow a
        simp only [show ¬(2:Fin 5).val<2 by decide,if_false]
        omega
      · have h := hLrow (el i)
        have hd := hlB i (by omega)
        have hf := hfive (el i) hd
        change neighboursIn G Q (el i)=3 at hf
        simp only [hi,if_false]
        omega
  · intro i hi
    exact hfive _ (hlB i hi)
  · intro i j hi
    rw [hmem,hfull i hi]
    change (eq j:V)∈Q\P ↔ _
    rw [mem_sdiff,hqP j]
    have hq := (eq j).property
    simp only [hq,true_and]
    omega
  · intro j
    rw [hla,hmem]
    exact hqP j
  · intro j
    exact hcore _ (hq6 j)

end Main7A2.Collab
#print axioms Main7A2.Collab.residual_ten_labels
