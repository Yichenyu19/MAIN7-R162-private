import Main7A2.R84CEightLabelling
open Main7 Finset Main7A2.AuditParity
namespace Main7A2.EightFullTables
theorem fin4_card_formula : ∀ s : Finset (Fin 4), s.card =
    (if (0:Fin 4)∈s then 1 else 0)+(if (1:Fin 4)∈s then 1 else 0)+
    (if (2:Fin 4)∈s then 1 else 0)+(if (3:Fin 4)∈s then 1 else 0) := by decide
theorem rows_code (R : Fin 4 → Finset (Fin 4)) (h : ∀ i, (R i).card=2) :
    ∃ a b c d : Fin 6, ∀ i j : Fin 4, j∈R i ↔ rowBit (rowAt a b c d i) j=true := by
  obtain ⟨a,ha⟩ := rowBit_exhaustive (R 0) (h 0)
  obtain ⟨b,hb⟩ := rowBit_exhaustive (R 1) (h 1)
  obtain ⟨c,hc⟩ := rowBit_exhaustive (R 2) (h 2)
  obtain ⟨d,hd⟩ := rowBit_exhaustive (R 3) (h 3)
  refine ⟨a,b,c,d,?_⟩
  intro i j
  fin_cases i
  · exact ha j
  · exact hb j
  · exact hc j
  · exact hd j
theorem columns_code {R : Fin 4 → Finset (Fin 4)} {a b c d : Fin 6}
    (h : ∀ i j : Fin 4, j∈R i ↔ rowBit (rowAt a b c d i) j=true)
    (hc : ∀ j : Fin 4, (univ.filter (fun i => j∈R i)).card=2) :
    ∀ j : Fin 4, colCount a b c d j=2 := by
  intro j
  have hh := hc j
  rw [fin4_card_formula] at hh
  simp only [mem_filter,mem_univ,true_and,h] at hh
  change colCount a b c d j=2 at hh
  exact hh
end Main7A2.EightFullTables

noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.SixDensityLocal
open EightFullTables
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Pulling the actual neighbours in a four-element layer back to
arbitrary Fin 4 coordinates preserves the row cardinal. -/
theorem indexed_filter_card (B : Finset V) (idx : B ≃ Fin 4) (P : V → Prop) [DecidablePred P] :
    ((univ : Finset (Fin 4)).filter (fun i => P (idx.symm i))).card=(B.filter P).card := by
  classical
  let e : Fin 4 ↪ V := idx.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let R := (univ : Finset (Fin 4)).filter (fun i => P (idx.symm i))
  have he : R.map e=B.filter P := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
      exact mem_filter.mpr ⟨(idx.symm i).property,(mem_filter.mp hi).2⟩
    · intro hv
      obtain ⟨hvB,hp⟩ := mem_filter.mp hv
      refine mem_map.mpr ⟨idx ⟨v,hvB⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · simpa only [Equiv.symm_apply_apply] using hp
      · change (idx.symm (idx ⟨v,hvB⟩) : V)=v
        rw [Equiv.symm_apply_apply]
  have hh := congrArg Finset.card he
  rw [card_map] at hh
  exact hh

theorem indexed_cross_rows (B D : Finset V) (bi : B ≃ Fin 4) (di : D ≃ Fin 4)
    (h : ∀ v∈B, neighboursIn G D v=2) :
    ∀ i : Fin 4, ((univ : Finset (Fin 4)).filter
      (fun j => G.Adj (bi.symm i : V) (di.symm j : V))).card=2 := by
  intro i
  rw [indexed_filter_card D di (G.Adj (bi.symm i : V))]
  have hh := h (bi.symm i : V) (bi.symm i).property
  rw [r35c_neighboursIn_card] at hh
  exact_mod_cast hh

theorem indexed_cross_cols (B D : Finset V) (bi : B ≃ Fin 4) (di : D ≃ Fin 4)
    (h : ∀ v∈D, neighboursIn G B v=2) :
    ∀ j : Fin 4, ((univ : Finset (Fin 4)).filter
      (fun i => G.Adj (bi.symm i : V) (di.symm j : V))).card=2 := by
  intro j
  have he : ((univ : Finset (Fin 4)).filter (fun i => G.Adj (bi.symm i : V) (di.symm j : V)))=
      (univ.filter (fun i => G.Adj (di.symm j : V) (bi.symm i : V))) := by
    ext i
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun e => e.symm,fun e => e.symm⟩
  rw [he,indexed_filter_card B bi (G.Adj (di.symm j : V))]
  have hh := h (di.symm j : V) (di.symm j).property
  rw [r35c_neighboursIn_card] at hh
  exact_mod_cast hh
end Main7A2.SixDensityLocal
#print axioms Main7A2.EightFullTables.rows_code
#print axioms Main7A2.EightFullTables.columns_code
#print axioms Main7A2.SixDensityLocal.indexed_filter_card
#print axioms Main7A2.SixDensityLocal.indexed_cross_rows
#print axioms Main7A2.SixDensityLocal.indexed_cross_cols
