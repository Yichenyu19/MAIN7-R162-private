import Main7A2.CollabMinFourEqualityPartition
import Main7A2.CollabMinFourEqualityCoverage
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal OneTwoCertificates
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem split_six_equiv (R S Q : Finset V)
    (hr : R.card=3) (hs : S.card=3)
    (hd : Disjoint R S) (hu : R∪S=Q) :
    ∃ e : Fin 6 ≃ Q,
      (∀ i : Fin 6, i.val < 3 → (e i:V)∈R) ∧
      (∀ i : Fin 6, 3 ≤ i.val → (e i:V)∈S) := by
  let er : Fin 3 ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hr)).symm
  let es : Fin 3 ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hs)).symm
  let dec : Fin 6 → Q := fun i =>
    if hi : i.val<3 then ⟨er ⟨i.val,hi⟩,by rw [←hu]; exact mem_union_left _ (er ⟨i.val,hi⟩).property⟩
    else ⟨es ⟨i.val-3,by omega⟩,by rw [←hu]; exact mem_union_right _ (es ⟨i.val-3,by omega⟩).property⟩
  have hsurj : Function.Surjective dec := by
    intro v
    have hv : (v:V)∈R∪S := by rw [hu]; exact v.property
    rcases mem_union.mp hv with hv|hv
    · let j := er.symm ⟨v,hv⟩
      refine ⟨⟨j.val,by have := j.isLt; omega⟩,Subtype.ext ?_⟩
      simp only [dec,dif_pos j.isLt]
      change (er j:V)=v
      simp [j]
    · let j := es.symm ⟨v,hv⟩
      refine ⟨⟨3+j.val,by have := j.isLt; omega⟩,Subtype.ext ?_⟩
      have hn : ¬3+j.val<3 := by omega
      simp only [dec,dif_neg hn]
      have hj : (⟨3+j.val-3,by have := j.isLt; omega⟩:Fin 3)=j := by
        apply Fin.ext
        change 3+j.val-3=j.val
        omega
      rw [hj]
      change (es j:V)=v
      simp [j]
  have hQ : Q.card=6 := by rw [←hu,card_union_of_disjoint hd,hr,hs]
  let e : Fin 6 ≃ Q := Equiv.ofBijective dec
    ((Fintype.bijective_iff_surjective_and_card dec).2
      ⟨hsurj,by rw [Fintype.card_fin,Fintype.card_coe,hQ]⟩)
  refine ⟨e,?_,?_⟩
  · intro i hi
    change (dec i:V)∈R
    simp only [dec,dif_pos hi]
    exact (er ⟨i.val,hi⟩).property
  · intro i hi
    change (dec i:V)∈S
    have hn : ¬i.val<3 := by omega
    simp only [dec,dif_neg hn]
    exact (es ⟨i.val-3,by omega⟩).property

theorem core_missing_indices (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v)
    (heq : ((degreeVertices G 4).card:ℤ)=2*inducedExcess G 5 univ)
    (h5 : (degreeClass G 5).card=0) (h6 : (degreeClass G 6).card=6)
    (e : Fin 6 ≃ degreeClass G 6) :
    ∃ f : Fin 6 → Fin 6, (∀ i, f i≠i) ∧ (∀ i, f (f i)=i) ∧
      (∀ i j, G.Adj (e i:V) (e j:V) → f i≠j) := by
  have hd (i : Fin 6) : G.degree (e i:V)=6 :=
    (mem_degreeClass G (e i:V) 6).1 (e i).property
  have hp (i : Fin 6) := min_four_equality_core_unique_nonadjacent hc hmin heq h5 h6 (hd i)
  choose r hr6 hrne hrN hrU using hp
  let f : Fin 6 → Fin 6 := fun i => e.symm ⟨r i,(mem_degreeClass G (r i) 6).2 (hr6 i)⟩
  have hf (i : Fin 6) : (e (f i):V)=r i := by simp [f]
  have hfix (i : Fin 6) : f i≠i := by
    intro h
    have hh := hf i
    rw [h] at hh
    exact hrne i hh.symm
  refine ⟨f,hfix,?_,?_⟩
  · intro i
    have he : r (f i)=(e i:V) := by
      symm
      apply hrU (f i) (e i:V) (hd i)
      · rw [hf]
        exact (hrne i).symm
      · rw [hf]
        exact fun h => hrN i h.symm
    apply e.injective
    apply Subtype.ext
    rw [hf,he]
  · intro i j h hij
    have hh := hf i
    rw [hij] at hh
    exact hrN i (hh ▸ h)

end Main7A2.Collab
#print axioms Main7A2.Collab.split_six_equiv
#print axioms Main7A2.Collab.core_missing_indices
