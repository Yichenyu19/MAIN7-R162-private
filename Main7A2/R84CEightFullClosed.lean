import Main7A2.R84CEightFourFives
open Main7 Finset Main7A2.AuditParity
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
namespace Main7A2.EightFullTables
def cycleWitness (a b c d : Fin 6) : Nat :=
  match 216*a.val+36*b.val+6*c.val+d.val with
  | 735 => 720
  | 925 => 912
  | 1260 => 864
  | _ => 0

theorem cycle_classification : ∀ a b c d : Fin 6,
    (∀ i : Fin 4, rowBit (rowAt a b c d i) i=false) →
    (∀ i j : Fin 4, rowBit (rowAt a b c d i) j=rowBit (rowAt a b c d j) i) →
    let k := cycleWitness a b c d
    (∀ i j : Fin 4, permC k i=permC k j → i=j) ∧
    (∀ i j : Fin 4, rowBit (rowAt a b c d i) j=true →
      allowed 0 (cleanLabel (permC k i)) (cleanLabel (permC k j))=true) := by decide
end Main7A2.EightFullTables

noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.SixDensityLocal
open EightFullTables
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem eight_zero_fives_impossible (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card=8)
    (h3 : (degreeClass G 3).card=0) (h4 : (degreeClass G 4).card=0)
    (h5 : (degreeClass G 5).card=0) : False := by
  classical
  let C := CleanSix G
  let W := degreeClass G 5
  have hC := (two_two_eight_saturation hc h2 hQ).1
  let ci : C ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hC)
  have hW : W=∅ := card_eq_zero.mp h5
  have hnW (v : V) : v∉W := by rw [hW]; simp
  have hwfalse (v : W) : False := hnW (v : V) v.property
  let wi : W ↪ Fin 4 := ⟨fun _ => 0,fun x _ _ => False.elim (hwfalse x)⟩
  have hrow (c : V) (hc' : c∈C) : neighboursIn G C c=2 := by
    have hh := eight_clean_residual_row hc h2 hQ h3 h4 hc'
    change ((G.neighborFinset c).filter (fun v => v∈C ∨ v∈W)).card=2 at hh
    have he : (G.neighborFinset c).filter (fun v => v∈C ∨ v∈W)=C.filter (G.Adj c) := by
      ext v
      simp [hW,SimpleGraph.mem_neighborFinset,and_comm]
    rw [he] at hh
    rw [r35c_neighboursIn_card]
    exact_mod_cast hh
  let R (i : Fin 4) := (univ : Finset (Fin 4)).filter (fun j => G.Adj (ci.symm i : V) (ci.symm j : V))
  obtain ⟨a,b,c,d,hrCode⟩ := rows_code R (indexed_cross_rows C C ci ci hrow)
  have hn (i : Fin 4) : rowBit (rowAt a b c d i) i=false := by
    cases h : rowBit (rowAt a b c d i) i
    · rfl
    · have hm := (hrCode i i).2 h
      exact False.elim (((mem_filter.mp hm).2).ne rfl)
  have hsym (i j : Fin 4) : rowBit (rowAt a b c d i) j=rowBit (rowAt a b c d j) i := by
    have he : j∈R i ↔ i∈R j := by
      simp only [R,mem_filter,mem_univ,true_and]
      exact ⟨fun e => e.symm,fun e => e.symm⟩
    rw [hrCode i j,hrCode j i] at he
    cases hi : rowBit (rowAt a b c d i) j <;> cases hj : rowBit (rowAt a b c d j) i <;> simp_all
  let k := cycleWitness a b c d
  obtain ⟨hinj,hallowed⟩ := cycle_classification a b c d hn hsym
  let ci' : C ↪ Fin 4 := ⟨fun x => permC k (ci x),fun x y he => ci.injective (hinj _ _ he)⟩
  apply eight_colour_of_residual hc h2 hQ h3 h4 0 ci' wi
  · intro x y e
    have hm : ci y∈R (ci x) := by
      apply mem_filter.mpr
      exact ⟨mem_univ _,by simpa only [Equiv.symm_apply_apply] using e⟩
    exact hallowed (ci x) (ci y) ((hrCode _ _).1 hm)
  · intro x y _
    exact False.elim (hwfalse y)
  · intro x y _
    exact False.elim (hwfalse x)

theorem eight_full_impossible (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card=8)
    (h3 : (degreeClass G 3).card=0) (h4 : (degreeClass G 4).card=0) : False := by
  rcases two_two_eight_five_population hc h2 hQ h3 h4 with h | h | h
  · exact eight_zero_fives_impossible hc h2 hQ h3 h4 h
  · exact eight_two_fives_impossible hc h2 hQ h3 h4 h
  · exact eight_four_fives_impossible hc h2 hQ h3 h4 h

end Main7A2.SixDensityLocal
#print axioms Main7A2.EightFullTables.cycle_classification
#print axioms Main7A2.SixDensityLocal.eight_zero_fives_impossible
#print axioms Main7A2.SixDensityLocal.eight_full_impossible
