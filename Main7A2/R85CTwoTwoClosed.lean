import Main7A2.R85CCubicLabelling
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.SixDensityLocal
open EightFullTables
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem two_two_cubic_impossible (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {v : V} (hv : G.degree v=3) : False := by
  classical
  obtain ⟨b,e,hb⟩ := cubic_five_neighbour hc h2 hQ hv
  let C := CleanSix G
  let D := CubicCore G v b
  obtain ⟨_,hC,_,_⟩ := two_two_other_low_profile hc h2 hQ (v:=v) (by omega) (by omega)
  have hD := cubic_core_card hc h2 hQ hv hb
  let ci : C ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hC)
  let di : D ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hD)
  let R (i : Fin 4) := (univ : Finset (Fin 4)).filter (fun j => G.Adj (ci.symm i : V) (di.symm j : V))
  have hr : ∀ i, (R i).card=2 :=
    indexed_cross_rows C D ci di (cubic_clean_core_rows hc h2 hQ hv hb e).1
  obtain ⟨a,b1,c,d,hrCode⟩ := rows_code R hr
  have hcol (j : Fin 4) : (univ.filter (fun i => j∈R i)).card =
      (C.filter (G.Adj (di.symm j : V))).card := by
    have he : (univ.filter (fun i => j∈R i)) =
        (univ.filter (fun i => G.Adj (di.symm j : V) (ci.symm i : V))) := by
      ext i
      simp only [R,mem_filter,mem_univ,true_and]
      exact ⟨fun h => h.symm,fun h => h.symm⟩
    rw [he,indexed_filter_card C ci (G.Adj (di.symm j : V))]
  have hcount (j : Fin 4) : colCount a b1 c d j=(C.filter (G.Adj (di.symm j : V))).card := by
    have hh := hcol j
    rw [fin4_card_formula] at hh
    simp only [mem_filter,mem_univ,true_and,hrCode] at hh
    change colCount a b1 c d j=_ at hh
    exact hh
  have hvD : v∈D := by simp [D,CubicCore]
  have hbD : b∈D := by simp [D,CubicCore]
  let iv := di ⟨v,hvD⟩
  let ib := di ⟨b,hbD⟩
  have hne : iv≠ib := by
    intro h
    have he := congrArg Subtype.val (di.injective h)
    change v=b at he
    rw [he,hb] at hv
    omega
  have hv0 : colCount a b1 c d iv=0 := by
    rw [hcount]
    change (C.filter (G.Adj (di.symm (di ⟨v,hvD⟩) : V))).card=0
    rw [Equiv.symm_apply_apply]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hh := (mem_filter.mp (mem_filter.mp hq).1).2 v (mem_filter.mp hq).2.symm
    omega
  obtain ⟨hF,hb2,_⟩ := two_two_cubic_clean_saturation hc h2 hQ hv hb e
  have hb' : colCount a b1 c d ib=2 := by
    rw [hcount]
    change (C.filter (G.Adj (di.symm (di ⟨b,hbD⟩) : V))).card=2
    rw [Equiv.symm_apply_apply]
    rw [r35c_neighboursIn_card] at hb2
    exact_mod_cast hb2
  have hrest (j : Fin 4) (hj : j≠iv) (hj' : j≠ib) : colCount a b1 c d j=3 := by
    let w := di.symm j
    have hwv : (w : V)≠v := by
      intro he
      have h' : w=⟨v,hvD⟩ := Subtype.ext he
      have h'' := congrArg di h'
      change di (di.symm j)=iv at h''
      rw [Equiv.apply_symm_apply] at h''
      exact hj h''
    have hwb : (w : V)≠b := by
      intro he
      have h' : w=⟨b,hbD⟩ := Subtype.ext he
      have h'' := congrArg di h'
      change di (di.symm j)=ib at h''
      rw [Equiv.apply_symm_apply] at h''
      exact hj' h''
    have hw : (w : V)∈FreeFull G :=
      (mem_insert.mp ((mem_insert.mp w.property).resolve_left hwv)).resolve_left hwb
    have hh := hF (w : V) hw
    rw [r35c_neighboursIn_card] at hh
    rw [hcount]
    exact_mod_cast hh
  have hM := CubicTable.matrix_classification a b1 c d ⟨iv,ib,hne,hv0,hb',hrest⟩
  let k := CubicTable.cubicWitness a b1 c d
  obtain ⟨hpc,hpw,hallowed⟩ := hM
  let ci' : C ↪ Fin 4 := ⟨fun x => permC k (ci x),fun x y he => ci.injective (hpc _ _ he)⟩
  let di' : D ↪ Fin 4 := ⟨fun x => permW k (di x),fun x y he => di.injective (hpw _ _ he)⟩
  apply cubic_colour_of_residual hc h2 hQ hv hb e ci' di'
  intro x y ey
  have hm : di y∈R (ci x) := by
    apply mem_filter.mpr
    exact ⟨mem_univ _,by simpa only [Equiv.symm_apply_apply] using ey⟩
  exact hallowed (ci x) (di y) ((hrCode _ _).1 hm)

theorem two_two_density (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10) :
    3≤2*edgeCount G-5*vertexCount (V := V) := by
  by_contra h
  have hb : 2*edgeCount G-5*vertexCount (V := V)≤2 := by omega
  have h3 := (two_two_bad_unique_cubic hc h2 hQ hb).1
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<(degreeClass G 3).card by omega)
  exact two_two_cubic_impossible hc h2 hQ ((mem_degreeClass G v 3).1 hv)

end Main7A2.SixDensityLocal
#print axioms Main7A2.SixDensityLocal.two_two_cubic_impossible
#print axioms Main7A2.SixDensityLocal.two_two_density
