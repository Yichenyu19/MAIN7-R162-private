import Main7A2.R84CIndexedRows
import Main7A2.R84CEightTwoFives
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.SixDensityLocal
open EightFullTables
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem eight_four_fives_impossible (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card=8)
    (h3 : (degreeClass G 3).card=0) (h4 : (degreeClass G 4).card=0)
    (h5 : (degreeClass G 5).card=4) : False := by
  classical
  let C := CleanSix G
  let W := degreeClass G 5
  have hC := (two_two_eight_saturation hc h2 hQ).1
  let ci : C ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hC)
  let wi : W ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact h5)
  obtain ⟨hw,hc'⟩ := eight_five_four_rows hc h2 hQ h3 h4 h5
  let R (i : Fin 4) := (univ : Finset (Fin 4)).filter (fun j => G.Adj (ci.symm i : V) (wi.symm j : V))
  have hr : ∀ i, (R i).card=2 := indexed_cross_rows C W ci wi hc'
  have hcol (j : Fin 4) : (univ.filter (fun i => j∈R i)).card=2 := by
    have he : (univ.filter (fun i => j∈R i)) =
        (univ.filter (fun i => G.Adj (ci.symm i : V) (wi.symm j : V))) := by
      ext i
      simp [R]
    rw [he]
    exact indexed_cross_cols C W ci wi hw j
  obtain ⟨a,b,c,d,hrCode⟩ := rows_code R hr
  let k := witness a b c d
  have hM := matrix_classification a b c d (columns_code hrCode hcol)
  change (tableType k=2 ∨ tableType k=3) ∧ _ at hM
  obtain ⟨ht,hpc,hpw,hallowed⟩ := hM
  let ci' : C ↪ Fin 4 := ⟨fun x => permC k (ci x),fun x y he => ci.injective (hpc _ _ he)⟩
  let wi' : W ↪ Fin 4 := ⟨fun x => permW k (wi x),fun x y he => wi.injective (hpw _ _ he)⟩
  apply eight_colour_of_residual hc h2 hQ h3 h4 (tableType k) ci' wi'
  · intro x y e
    exact False.elim (eight_clean_independent_of_two_fives hc h2 hQ h3 h4 hc' x x.property y y.property e)
  · intro x y e
    have hm : wi y∈R (ci x) := by
      apply mem_filter.mpr
      exact ⟨mem_univ _,by simpa only [Equiv.symm_apply_apply] using e⟩
    exact hallowed (ci x) (wi y) ((hrCode _ _).1 hm)
  · have hf : ∀ (t : Fin 4) (i j : Fin 4), (t=2 ∨ t=3) → i≠j →
      allowed t (fiveLabel i) (fiveLabel j)=true := by decide
    intro x y e
    exact hf _ _ _ ht (fun h => e.ne (congrArg Subtype.val (wi'.injective h)))
end Main7A2.SixDensityLocal
#print axioms Main7A2.SixDensityLocal.eight_four_fives_impossible
