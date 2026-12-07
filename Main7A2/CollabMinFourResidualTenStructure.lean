import Main7A2.CollabMinFourResidualEight
import Main7A2.CollabOneTwoFourNormalize
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.Collab
open SixDensityLocal OneTwoCertificates
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem residual_ten_structure (hc : SixCritical G) (hmin : ∀ v, 4≤G.degree v)
    (h4 : (degreeClass G 4).card=3) (h5 : (degreeClass G 5).card=2)
    (h6 : (degreeClass G 6).card=5) :
    ∃ a, G.degree a=4 ∧ (FullRow G a).card=2 ∧
      (∀ z, G.degree z=4 → z≠a → FullRow G z=degreeClass G 6 \ FullRow G a) ∧
      (∀ v, G.degree v=5 → neighboursIn G (degreeClass G 6) v=3) ∧
      (∀ q, G.degree q=6 → 3≤neighboursIn G (degreeClass G 6) q) := by
  obtain ⟨hclean,ht,hAQ,hBQ⟩ := residual_ten_incidence_shape hc hmin h4 h5 h6
  obtain ⟨a,ha⟩ := card_eq_one.mp ht
  have ha' : a∈(degreeClass G 4).filter (fun z => (FullRow G z).card=2) := by
    rw [ha]
    simp
  have ha4 := (mem_degreeClass G a 4).1 (mem_filter.mp ha').1
  have haR := (mem_filter.mp ha').2
  refine ⟨a,ha4,haR,?_,?_,?_⟩
  · intro z hz hza
    have hR := residual_private_disjoint hc ha4 hz hza haR
    have hs : FullRow G z⊆degreeClass G 6 \ FullRow G a := by
      intro q hq
      exact mem_sdiff.mpr ⟨residual_fullRow_subset z hq,fun hh => disjoint_left.mp hR hh hq⟩
    have hne : (FullRow G z).card≠2 := by
      intro h
      have hm : z∈(degreeClass G 4).filter (fun w => (FullRow G w).card=2) :=
        mem_filter.mpr ⟨(mem_degreeClass G z 4).2 hz,h⟩
      rw [ha,mem_singleton] at hm
      exact hza hm
    have hlow := min_four_full_row_two hc z
    rw [residual_fullRow_card] at hlow
    have hcard : (degreeClass G 6 \ FullRow G a).card=3 := by
      rw [card_sdiff_of_subset (residual_fullRow_subset a),h6,haR]
    exact eq_of_subset_of_card_le hs (by omega)
  · intro v hv
    have he : (∑ _w∈degreeClass G 5,(3:ℤ))=∑ w∈degreeClass G 5,
      neighboursIn G (degreeClass G 6) w := by
      change (∑ _w∈degreeClass G 5,(3:ℤ))=edgesBetween G (degreeClass G 5) (degreeClass G 6)
      simp [h5,hBQ]
    exact ((sum_eq_sum_iff_of_le (fun w hw => residual_five_full_three hc hmin h5
      ((mem_degreeClass G w 5).1 hw))).mp he v ((mem_degreeClass G v 5).2 hv)).symm
  · intro q hq
    apply min_four_active_full_three hc hmin ((mem_degreeClass G q 6).2 hq)
    rw [card_eq_zero.mp hclean]
    exact notMem_empty q

/-- Join two finite equivalences along a disjoint partition; the original
label order is retained. -/
def residualJoinFun {m n : ℕ} {R S T : Finset V}
    (e : Fin m ≃ R) (f : Fin n ≃ S) (hu : R∪S=T) (i : Fin (m+n)) : T :=
  if hi : i.val<m then ⟨e ⟨i.val,hi⟩,by rw [←hu]; exact mem_union_left _ (e ⟨i.val,hi⟩).property⟩
  else ⟨f ⟨i.val-m,by omega⟩,by rw [←hu]; exact mem_union_right _ (f ⟨i.val-m,by omega⟩).property⟩

def residualJoin {m n : ℕ} {R S T : Finset V}
    (e : Fin m ≃ R) (f : Fin n ≃ S) (hd : Disjoint R S) (hu : R∪S=T) :
    Fin (m+n) ≃ T := by
  let g := residualJoinFun e f hu
  have hsurj : Function.Surjective g := by
    intro v
    have hv : (v:V)∈R∪S := by rw [hu]; exact v.property
    rcases mem_union.mp hv with h|h
    · let i := e.symm ⟨v,h⟩
      refine ⟨⟨i.val,by have := i.isLt; omega⟩,Subtype.ext ?_⟩
      simp only [g,residualJoinFun,dif_pos i.isLt]
      change (e i:V)=v
      simp [i]
    · let j := f.symm ⟨v,h⟩
      refine ⟨⟨m+j.val,by have := j.isLt; omega⟩,Subtype.ext ?_⟩
      have hn : ¬m+j.val<m := by omega
      simp only [g,residualJoinFun,dif_neg hn]
      have hj : (⟨m+j.val-m,by have := j.isLt; omega⟩:Fin n)=j := by
        apply Fin.ext
        change m+j.val-m=j.val
        omega
      rw [hj]
      change (f j:V)=v
      simp [j]
  have hr := Fintype.card_congr e
  have hs := Fintype.card_congr f
  rw [Fintype.card_fin,Fintype.card_coe] at hr hs
  have hc : Fintype.card (Fin (m+n))=Fintype.card T := by
    rw [Fintype.card_fin,Fintype.card_coe,←hu,card_union_of_disjoint hd,←hr,←hs]
  exact Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).2 ⟨hsurj,hc⟩)

theorem residualJoin_left {m n : ℕ} {R S T : Finset V}
    (e : Fin m ≃ R) (f : Fin n ≃ S) (hd : Disjoint R S) (hu : R∪S=T)
    (i : Fin m) :
    (residualJoin e f hd hu ⟨i.val,by have := i.isLt; omega⟩:V)=(e i:V) := by
  change (residualJoinFun e f hu ⟨i.val,_⟩:V)=(e i:V)
  simp [residualJoinFun,i.isLt]

theorem residualJoin_right {m n : ℕ} {R S T : Finset V}
    (e : Fin m ≃ R) (f : Fin n ≃ S) (hd : Disjoint R S) (hu : R∪S=T)
    (j : Fin n) :
    (residualJoin e f hd hu ⟨m+j.val,by have := j.isLt; omega⟩:V)=(f j:V) := by
  change (residualJoinFun e f hu ⟨m+j.val,_⟩:V)=(f j:V)
  have hn : ¬m+j.val<m := by omega
  simp only [residualJoinFun,dif_neg hn]
  congr 2
  apply Fin.ext
  change m+j.val-m=j.val
  omega

end Main7A2.Collab
#print axioms Main7A2.Collab.residual_ten_structure
#print axioms Main7A2.Collab.residualJoin
